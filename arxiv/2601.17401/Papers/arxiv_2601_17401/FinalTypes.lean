module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Dragutinović, "An identity relating
   $n$-nacci numbers, partitions, and products of binomial coefficients", arXiv:2601.17401,
   https://arxiv.org/abs/2601.17401. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ShimuraVariety.PelStratification.EkedahlOort
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Bounds.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Final Types and Their Associated Partitions

This module formalizes Section 2 of Dušan Dragutinović, *An identity relating $n$-nacci numbers,
partitions, and products of binomial coefficients* (`arXiv:2601.17401`).

A final type of length `g` is an Oort elementary sequence `ν.toSeq : Fin (g + 1) → ℕ` satisfying
`EkedahlOort.IsElementarySeq` (`ν 0 = 0` and `ν i ≤ ν (i + 1) ≤ ν i + 1` for `i < g`), extended
to `ℕ → ℕ` by constancy above `g`. Iterating `ν` at `g` stabilizes at `fixedIndex ν = ν^[g] g`,
coinciding with `EkedahlOort.pRank ν.toSeq` (`fixedIndex_eq_pRank`), the largest `f ≤ g` such that
`ν i = i` for all `i ≤ f`. Recording the positive successive differences `ν^[i] g - ν^[i + 1] g`
produces an integer partition `deltaOfFinalType ν` of `g - fixedIndex ν`.

## Main declarations

* `Papers.arxiv_2601_17401.FinalType`: final types of length `g` backed by
  `EkedahlOort.IsElementarySeq`, equipped with `FunLike`, pointwise `PartialOrder`, `DecidableEq`,
  `equivElementarySeq`, `orderIsoElementarySeq`, and `Fintype` of cardinality `2 ^ g`
  (`equivFinBool`, `card_finalType`).
* `Papers.arxiv_2601_17401.FinalType.fixedIndex`: the stabilized iterate `ν^[g] g`, together
  with `fixedIndex_eq_pRank`, `isGreatest_fixedIndex`, `fixedIndex_eq_zero_iff`, and
  `card_finalType_fixedIndex_eq_zero`.
* `Papers.arxiv_2601_17401.sortedParts`: decreasingly sorted parts list of an integer partition.
* `Papers.arxiv_2601_17401.deltaDiff` and `Papers.arxiv_2601_17401.deltaOfFinalType`:
  successive iterate differences and the partition of `g - ν.fixedIndex` associated to `ν`.
* `Papers.arxiv_2601_17401.HasPartitionWith` and `Papers.arxiv_2601_17401.hasPartitionWith_iff`:
  relation expressing that `ν` has fixed index `f` and associated partition `δ`, and its
  characterization by pinned values at suffix-sum checkpoints.
* `Papers.arxiv_2601_17401.prodAdjChoose`: product of binomial coefficients of adjacent entries
  in a list.
* `Papers.arxiv_2601_17401.card_hasPartitionWith`: the number of final types realizing a fixed
  partition `δ` of `g - f` equals `prodAdjChoose (sortedParts δ)`.
* `Papers.arxiv_2601_17401.sum_partition_prodAdjChoose`: summing `prodAdjChoose (sortedParts δ)`
  over all partitions `δ` of `g ≥ 1` yields `2 ^ (g - 1)`.
* `Papers.arxiv_2601_17401.card_hasPartitionWith_eq_one_iff` and
  `Papers.arxiv_2601_17401.uniqueFinalTypeOfReplicate`: characterization of partitions with a
  unique realizing final type as rectangular partitions `Multiset.replicate e d`, and the explicit
  piecewise formula for that unique final type.

## Source correspondence

* Subsection `subsec:final_types` (`FinalType`, `equivElementarySeq`, `orderIsoElementarySeq`,
  `equivFinBool`, `card_finalType`, `fixedIndex`, `fixedIndex_eq_pRank`, `isGreatest_fixedIndex`,
  `fixedIndex_eq_zero_iff`, `card_finalType_fixedIndex_eq_zero`).
* Subsection `subsec:partitions_coming_from_final_types`, equations `eqn:definition_delta` and
  `eqn:nu_det_by_delta` (`deltaDiff`, `deltaOfFinalType`, `HasPartitionWith`,
  `hasPartitionWith_iff`).
* Proposition `prop_partitioF_finaltype_identity` (`card_hasPartitionWith`).
* Corollary `cor:nice_identity_g_g` (`sum_partition_prodAdjChoose`).
* Corollary `cor:unique_nu_for_fixed_delta` (`card_hasPartitionWith_eq_one_iff`,
  `uniqueFinalTypeOfReplicate`).

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped Finset List

namespace Papers.arxiv_2601_17401

/-! ### Final types of length `g` -/

/-- A final type of length `g` is an Oort elementary sequence `toSeq : Fin (g + 1) → ℕ`
satisfying `EkedahlOort.IsElementarySeq`. Coercing to `ℕ → ℕ` extends `toSeq` by constancy above
`g` so iteration `ν^[k]` is defined directly on `ℕ`. -/
@[ext]
structure FinalType (g : ℕ) where
  /-- Underlying Oort elementary sequence `Fin (g + 1) → ℕ` of the final type. -/
  toSeq : Fin (g + 1) → ℕ
  /-- The sequence satisfies `EkedahlOort.IsElementarySeq`. -/
  isElementarySeq' : EkedahlOort.IsElementarySeq toSeq

namespace FinalType

section Basic

variable {g : ℕ}

/-- Every `ν : FinalType g` satisfies `EkedahlOort.IsElementarySeq ν.toSeq`. -/
theorem isElementarySeq (ν : FinalType g) : EkedahlOort.IsElementarySeq ν.toSeq :=
  ν.isElementarySeq'

/-- Coercion of a `FinalType g` to a constant-above-`g` function `ℕ → ℕ`. -/
instance instFunLike : FunLike (FinalType g) ℕ ℕ where
  coe ν i := ν.toSeq ⟨min i g, Nat.lt_succ_of_le (Nat.min_le_right i g)⟩
  coe_injective ν₁ ν₂ h := by
    cases ν₁
    cases ν₂
    congr
    funext k
    have hk := congrFun h k.val
    have hmin : min k.val g = k.val := Nat.min_eq_left (Nat.lt_succ_iff.mp k.isLt)
    have hfin :
        (⟨min k.val g, Nat.lt_succ_of_le (Nat.min_le_right k.val g)⟩ : Fin (g + 1)) = k :=
      Fin.ext hmin
    simpa [hfin] using hk

theorem coe_apply (ν : FinalType g) (i : ℕ) :
    ν i = ν.toSeq ⟨min i g, Nat.lt_succ_of_le (Nat.min_le_right i g)⟩ :=
  rfl

/-- Evaluating the function coercion `⇑ν` at `k.val` recovers `ν.toSeq k`. -/
theorem coe_toSeq (ν : FinalType g) (k : Fin (g + 1)) : ν k.val = ν.toSeq k := by
  change ν.toSeq ⟨min k.val g, Nat.lt_succ_of_le (Nat.min_le_right k.val g)⟩ = ν.toSeq k
  congr 1
  exact Fin.ext (Nat.min_eq_left (Nat.lt_succ_iff.mp k.isLt))

/-- Construct a `FinalType g` from a function `f : ℕ → ℕ` satisfying `f 0 = 0` and unit steps
on `{0, ..., g - 1}` (truncating inputs above `g` to `g`). -/
@[expose]
def ofFun (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hm : ∀ i < g, f i ≤ f (i + 1) ∧ f (i + 1) ≤ f i + 1) : FinalType g where
  toSeq i := f i.val
  isElementarySeq' := ⟨h0, fun i ↦ hm i.val i.isLt⟩

theorem ofFun_apply (f : ℕ → ℕ) (h0 hm) (i : ℕ) :
    ofFun (g := g) f h0 hm i = f (min i g) :=
  rfl

theorem ofFun_apply_of_le (f : ℕ → ℕ) (h0 hm) {i : ℕ} (hi : i ≤ g) :
    ofFun (g := g) f h0 hm i = f i := by
  simp [ofFun_apply, Nat.min_eq_left hi]

theorem ofFun_apply_of_const_above (f : ℕ → ℕ) (h0 hm) (hc : ∀ i ≥ g, f i = f g) (i : ℕ) :
    ofFun (g := g) f h0 hm i = f i := by
  rcases le_or_gt i g with hi | hi
  · exact ofFun_apply_of_le f h0 hm hi
  · rw [ofFun_apply, Nat.min_eq_right hi.le, hc i hi.le]

@[ext]
theorem ext_apply {ν₁ ν₂ : FinalType g} (h : ∀ i, ν₁ i = ν₂ i) : ν₁ = ν₂ :=
  DFunLike.ext ν₁ ν₂ h

@[simp, grind =]
theorem apply_zero (ν : FinalType g) : ν 0 = 0 := by
  simpa [coe_apply] using ν.isElementarySeq.apply_zero

/-- For `i ≥ g`, a final type of length `g` takes the constant value `ν g`. -/
theorem apply_eq_of_ge (ν : FinalType g) {i : ℕ} (hi : g ≤ i) : ν i = ν g := by
  simp [coe_apply, Nat.min_eq_right hi]

/-- Two final types of length `g` are equal if they agree on `{0, ..., g}`. -/
theorem ext_le {ν₁ ν₂ : FinalType g} (h : ∀ i ≤ g, ν₁ i = ν₂ i) : ν₁ = ν₂ := by
  apply FinalType.ext
  funext k
  have hk := h k.val (Nat.lt_succ_iff.mp k.isLt)
  simpa [coe_toSeq] using hk

/-- Every single step of a final type increases by at most `1`. -/
theorem step_le_one (ν : FinalType g) (i : ℕ) : ν (i + 1) ≤ ν i + 1 := by
  rcases lt_or_ge i g with hi | hi
  · let k : Fin g := ⟨i, hi⟩
    have hstep := ν.isElementarySeq.succ_le_castSucc_add_one k
    simpa [← coe_toSeq, k] using hstep
  · rw [ν.apply_eq_of_ge (by omega : g ≤ i + 1), ν.apply_eq_of_ge hi]
    exact Nat.le_succ _

/-- Every final type is monotone on `ℕ`. -/
theorem mono (ν : FinalType g) : Monotone ν := fun _ _ hij ↦
  ν.isElementarySeq.monotone (Fin.mk_le_mk.mpr (min_le_min_right g hij))

/-- A final type is `1`-Lipschitz upward: `ν (a + b) ≤ ν a + b` for all `a, b : ℕ`. -/
theorem apply_add_le (ν : FinalType g) (a b : ℕ) : ν (a + b) ≤ ν a + b := by
  let i : Fin (g + 1) := ⟨min a g, Nat.lt_succ_of_le (Nat.min_le_right a g)⟩
  let j : Fin (g + 1) := ⟨min (a + b) g, Nat.lt_succ_of_le (Nat.min_le_right (a + b) g)⟩
  have hij : i ≤ j := Fin.mk_le_mk.mpr (min_le_min_right g (Nat.le_add_right a b))
  have h := ν.isElementarySeq.apply_le_add_sub hij
  have hsub : j.val - i.val ≤ b := by dsimp [i, j]; omega
  exact h.trans (Nat.add_le_add_left hsub (ν a))

/-- A final type never exceeds its input: `ν i ≤ i` for all `i : ℕ`. -/
theorem apply_le_self (ν : FinalType g) (i : ℕ) : ν i ≤ i :=
  (ν.isElementarySeq.apply_le_val
    ⟨min i g, Nat.lt_succ_of_le (Nat.min_le_right i g)⟩).trans (Nat.min_le_left i g)

/-- All values of a final type of length `g` are bounded above by `g`. -/
theorem apply_le_g (ν : FinalType g) (i : ℕ) : ν i ≤ g :=
  (ν.isElementarySeq.apply_le_val
    ⟨min i g, Nat.lt_succ_of_le (Nat.min_le_right i g)⟩).trans (Nat.min_le_right i g)

/-- For fixed `x`, iterating `ν` produces a non-increasing sequence `k ↦ ν^[k] x`. -/
theorem iterate_antitone (ν : FinalType g) (x : ℕ) : Antitone (fun k ↦ ν^[k] x) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [Function.iterate_succ_apply']
  exact ν.apply_le_self _

/-- Every iterate of `ν` at `x` is at most `x`. -/
theorem iterate_le_self (ν : FinalType g) (k x : ℕ) : ν^[k] x ≤ x := by
  simpa using ν.iterate_antitone x (Nat.zero_le k)

/-- Each iterate `ν^[k]` is monotone in its argument. -/
theorem iterate_mono (ν : FinalType g) (k : ℕ) : Monotone (ν^[k]) :=
  ν.mono.iterate k

/-- Pointwise partial order on `FinalType g`. -/
instance instPartialOrder : PartialOrder (FinalType g) :=
  PartialOrder.lift (⇑·) DFunLike.coe_injective

@[simp]
theorem le_def {ν₁ ν₂ : FinalType g} : ν₁ ≤ ν₂ ↔ ∀ i, ν₁ i ≤ ν₂ i :=
  Iff.rfl

/-- Pointwise comparison of final types of length `g` is determined on `{0, ..., g}`. -/
theorem le_iff_forall_le_g {ν₁ ν₂ : FinalType g} :
    ν₁ ≤ ν₂ ↔ ∀ i ≤ g, ν₁ i ≤ ν₂ i := by
  rw [le_def]
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  rcases le_or_gt i g with hi | hi
  · exact h i hi
  · rw [ν₁.apply_eq_of_ge hi.le, ν₂.apply_eq_of_ge hi.le]
    exact h g le_rfl

/-- Decidable equality on `FinalType g` decided by agreement on `Fin (g + 1)`. -/
instance instDecidableEq : DecidableEq (FinalType g) := fun ν₁ ν₂ ↦
  decidable_of_iff (∀ i : Fin (g + 1), ν₁.toSeq i = ν₂.toSeq i)
    ⟨fun h ↦ FinalType.ext (funext h), fun h i ↦ by rw [h]⟩

end Basic

/-! ### Bridge to `EkedahlOort.IsElementarySeq`, `Fin g → Bool`, and cardinality `2 ^ g` -/

section Enumeration

/-- Canonical equivalence between `FinalType g` and the upstream `EkedahlOort.IsElementarySeq`
carrier on `Fin (g + 1) → ℕ`. -/
@[expose]
def equivElementarySeq (g : ℕ) :
    FinalType g ≃ {φ : Fin (g + 1) → ℕ // EkedahlOort.IsElementarySeq φ} where
  toFun ν := ⟨ν.toSeq, ν.isElementarySeq'⟩
  invFun φ := ⟨φ.1, φ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivElementarySeq_apply_coe {g : ℕ} (ν : FinalType g) :
    (equivElementarySeq g ν : Fin (g + 1) → ℕ) = ν.toSeq :=
  rfl

@[simp]
theorem equivElementarySeq_symm_apply_toSeq {g : ℕ}
    (φ : {φ : Fin (g + 1) → ℕ // EkedahlOort.IsElementarySeq φ}) :
    ((equivElementarySeq g).symm φ).toSeq = φ.1 :=
  rfl

/-- Order isomorphism between `FinalType g` and `{φ // EkedahlOort.IsElementarySeq φ}`
under pointwise order. -/
def orderIsoElementarySeq (g : ℕ) :
    FinalType g ≃o {φ : Fin (g + 1) → ℕ // EkedahlOort.IsElementarySeq φ} where
  toEquiv := equivElementarySeq g
  map_rel_iff' {ν₁ ν₂} := by
    change ν₁.toSeq ≤ ν₂.toSeq ↔ ν₁ ≤ ν₂
    rw [le_iff_forall_le_g]
    constructor
    · intro h i hi
      simpa [coe_apply, Nat.min_eq_left hi] using h ⟨i, Nat.lt_succ_of_le hi⟩
    · intro h k
      simpa [coe_toSeq] using h k.val (Nat.lt_succ_iff.mp k.isLt)

/-- Equivalence between final types of length `g` and Boolean step vectors `Fin g → Bool`,
obtained from `EkedahlOort.elementarySeqEquivBool` where the `i`-th Boolean records
`ν (i + 1) = ν i + 1`. -/
@[expose]
def equivFinBool (g : ℕ) : FinalType g ≃ (Fin g → Bool) :=
  (equivElementarySeq g).trans (EkedahlOort.elementarySeqEquivBool g)

@[simp]
theorem equivFinBool_apply {g : ℕ} (ν : FinalType g) (i : Fin g) :
    equivFinBool g ν i = decide (ν i.val < ν (i.val + 1)) := by
  change EkedahlOort.stepIndicator ν.toSeq i = decide (ν i.val < ν (i.val + 1))
  rw [EkedahlOort.stepIndicator_apply]
  simp only [← coe_toSeq, Fin.val_castSucc, Fin.val_succ]

/-- At `0`, `(equivFinBool g).symm b` evaluates to `0`. -/
theorem equivFinBool_symm_apply_zero {g : ℕ} (b : Fin g → Bool) :
    (equivFinBool g).symm b 0 = 0 :=
  apply_zero _

/-- Stepping `(equivFinBool g).symm b` at `i < g` adds `(b ⟨i, hi⟩).toNat`. -/
theorem equivFinBool_symm_apply_succ {g : ℕ} (b : Fin g → Bool) {i : ℕ} (hi : i < g) :
    (equivFinBool g).symm b (i + 1) = (equivFinBool g).symm b i + (b ⟨i, hi⟩).toNat := by
  let k : Fin g := ⟨i, hi⟩
  have hcoe : ((equivFinBool g).symm b).toSeq = EkedahlOort.elementarySeqOfBool b := rfl
  have h1 := congrFun hcoe k.succ
  have h0 := congrFun hcoe k.castSucc
  have hs := EkedahlOort.elementarySeqOfBool_succ b k
  simp only [← coe_toSeq, Fin.val_succ, Fin.val_castSucc] at h1 h0
  rw [h1, h0, hs]
  cases b k <;> simp

/-- Above `g`, `(equivFinBool g).symm b` takes the constant value at `g`. -/
theorem equivFinBool_symm_apply_of_ge {g : ℕ} (b : Fin g → Bool) {i : ℕ} (hi : g ≤ i) :
    (equivFinBool g).symm b i = (equivFinBool g).symm b g :=
  apply_eq_of_ge _ hi

/-- Explicit count formula for `(equivFinBool g).symm b i`: the number of indices `j < i` where
`b j = true`. -/
theorem equivFinBool_symm_apply {g : ℕ} (b : Fin g → Bool) (i : ℕ) :
    (equivFinBool g).symm b i = #{j : Fin g | j.val < i ∧ b j = true} := by
  have hcoe : ((equivFinBool g).symm b).toSeq = EkedahlOort.elementarySeqOfBool b := rfl
  rw [coe_apply, hcoe, EkedahlOort.elementarySeqOfBool_apply]
  have hfilt :
      Finset.univ.filter (fun j : Fin g ↦ j.val < min i g) =
        Finset.univ.filter (fun j : Fin g ↦ j.val < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff, and_iff_left_iff_imp]
    exact fun _ ↦ j.isLt
  change ∑ j ∈ Finset.univ.filter (fun j : Fin g ↦ j.val < min i g),
      (if b j then 1 else 0) = _
  rw [hfilt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    mul_one]
  refine congrArg Finset.card ?_
  ext j
  simp [and_comm]

/-- Finite enumeration of `FinalType g` induced by `equivFinBool g`. -/
instance instFintype (g : ℕ) : Fintype (FinalType g) :=
  Fintype.ofEquiv (Fin g → Bool) (equivFinBool g).symm

/-- There are `2 ^ g` final types of length `g`, derived from `EkedahlOort.card_elementarySeq`. -/
@[simp]
theorem card_finalType (g : ℕ) : Fintype.card (FinalType g) = 2 ^ g := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (equivElementarySeq g),
    EkedahlOort.card_elementarySeq]

end Enumeration

/-! ### Fixed index `f(ν) = ν^[g] g` -/

section FixedIndex

variable {g : ℕ}

/-- The fixed index `f(ν) = ν^[g] g` of a final type `ν` of length `g`. -/
def fixedIndex (ν : FinalType g) : ℕ :=
  ν^[g] g

theorem fixedIndex_def (ν : FinalType g) : ν.fixedIndex = ν^[g] g := by
  rfl

/-- The fixed index of `ν : FinalType g` never exceeds `g`. -/
theorem fixedIndex_le (ν : FinalType g) : ν.fixedIndex ≤ g :=
  ν.iterate_le_self g g

private theorem strict_descent_or_stabilize (ν : FinalType g) :
    ∀ k ≤ g, ν^[k] g = ν^[k + 1] g ∨ ν^[k] g ≤ g - k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih (by omega) with heq | hbound
    · left
      calc
        ν^[k + 1] g = ν (ν^[k] g) := Function.iterate_succ_apply' ν k g
        _ = ν (ν^[k + 1] g) := by rw [heq]
        _ = ν^[k + 2] g := (Function.iterate_succ_apply' ν (k + 1) g).symm
    · have hle : ν^[k + 1] g ≤ ν^[k] g := ν.iterate_antitone g (Nat.le_succ k)
      rcases eq_or_lt_of_le hle with hstab | hlt
      · left
        calc
          ν^[k + 1] g = ν (ν^[k] g) := Function.iterate_succ_apply' ν k g
          _ = ν (ν^[k + 1] g) := by rw [← hstab]
          _ = ν^[k + 2] g := (Function.iterate_succ_apply' ν (k + 1) g).symm
      · right; omega

private theorem fixed_at_fixedIndex (ν : FinalType g) : ν ν.fixedIndex = ν.fixedIndex := by
  rcases strict_descent_or_stabilize ν g le_rfl with heq | hzero
  · rw [fixedIndex_def, ← Function.iterate_succ_apply' ν g g]
    exact heq.symm
  · have hz : ν.fixedIndex = 0 := by
      rw [fixedIndex_def]
      exact Nat.eq_zero_of_le_zero (by simpa using hzero)
    rw [hz, ν.apply_zero]

/-- If `ν m = m`, then `ν i = i` for every `i ≤ m`. -/
theorem apply_eq_self_of_fixed (ν : FinalType g) {m : ℕ} (hm : ν m = m) {i : ℕ} (hi : i ≤ m) :
    ν i = i := by
  have hmg : m ≤ g := hm ▸ ν.apply_le_g m
  let kf : Fin (g + 1) := ⟨m, Nat.lt_succ_of_le hmg⟩
  let mf : Fin (g + 1) := ⟨i, Nat.lt_succ_of_le (hi.trans hmg)⟩
  have hkf : ν.toSeq kf = kf.val := by simpa [kf, ← coe_toSeq] using hm
  have hmf := ν.isElementarySeq.apply_eq_val_of_le (m := mf) (k := kf) (Fin.mk_le_mk.mpr hi) hkf
  simpa [mf, ← coe_toSeq] using hmf

/-- A final type fixes every `i ≤ ν.fixedIndex`. -/
theorem apply_eq_self_of_le_fixedIndex (ν : FinalType g) {i : ℕ} (hi : i ≤ ν.fixedIndex) :
    ν i = i :=
  ν.apply_eq_self_of_fixed ν.fixed_at_fixedIndex hi

private theorem le_iterate_of_forall_fixed (ν : FinalType g) {f : ℕ} (hf : f ≤ g)
    (hfix : ∀ i ≤ f, ν i = i) (k : ℕ) : f ≤ ν^[k] g := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hfix f le_rfl).symm.trans_le (ν.mono ih)

/-- `ν.fixedIndex` is the greatest `f ≤ g` such that `ν i = i` for every `i ≤ f`. -/
theorem isGreatest_fixedIndex (ν : FinalType g) :
    IsGreatest {f | f ≤ g ∧ ∀ i ≤ f, ν i = i} ν.fixedIndex :=
  ⟨⟨ν.fixedIndex_le, fun _ hi ↦ ν.apply_eq_self_of_le_fixedIndex hi⟩,
    fun _ ⟨hf, hfix⟩ ↦ le_iterate_of_forall_fixed ν hf hfix g⟩

/-- Every iterate `ν^[k] g` is bounded below by `ν.fixedIndex`. -/
theorem fixedIndex_le_iterate (ν : FinalType g) (k : ℕ) : ν.fixedIndex ≤ ν^[k] g :=
  le_iterate_of_forall_fixed ν ν.fixedIndex_le (fun _ hi ↦ ν.apply_eq_self_of_le_fixedIndex hi) k

/-- Once `ν^[m] g ≤ ν.fixedIndex` (or `g ≤ m`), all subsequent iterates equal `ν.fixedIndex`. -/
theorem iterate_eq_fixedIndex_of_le (ν : FinalType g) {m k : ℕ}
    (hm : ν^[m] g ≤ ν.fixedIndex) (hmk : m ≤ k) : ν^[k] g = ν.fixedIndex :=
  le_antisymm ((ν.iterate_antitone g hmk).trans hm) (ν.fixedIndex_le_iterate k)

/-- For `k ≥ g`, `ν^[k] g = ν.fixedIndex`. -/
theorem iterate_eq_fixedIndex_of_ge_g (ν : FinalType g) {k : ℕ} (hk : g ≤ k) :
    ν^[k] g = ν.fixedIndex :=
  ν.iterate_eq_fixedIndex_of_le le_rfl hk

/-- The fixed index `ν.fixedIndex` coincides with `EkedahlOort.pRank ν.toSeq`. -/
theorem fixedIndex_eq_pRank (ν : FinalType g) : ν.fixedIndex = EkedahlOort.pRank ν.toSeq := by
  rw [EkedahlOort.pRank_def]
  have hfilt :
      (Finset.univ.filter fun i : Fin g ↦ ν.toSeq i.succ = i.val + 1) =
        Finset.univ.filter fun i : Fin g ↦ i.val < ν.fixedIndex := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      have hmem : i.val + 1 ∈ {f | f ≤ g ∧ ∀ j ≤ f, ν j = j} := by
        refine ⟨i.isLt, fun j hj ↦ ?_⟩
        have hjg : j ≤ g := hj.trans i.isLt
        have hle : (⟨j, Nat.lt_succ_of_le hjg⟩ : Fin (g + 1)) ≤ i.succ := Fin.mk_le_mk.mpr hj
        simpa [coe_apply, Nat.min_eq_left hjg] using ν.isElementarySeq.apply_eq_val_of_le hle hi
      exact Nat.lt_of_succ_le (ν.isGreatest_fixedIndex.2 hmem)
    · intro hi
      have hfix := ν.apply_eq_self_of_le_fixedIndex (Nat.succ_le_of_lt hi)
      simpa [← coe_toSeq] using hfix
  change _ = (Finset.univ.filter fun i : Fin g ↦ ν.toSeq i.succ = i.val + 1).card
  rw [hfilt]
  conv_lhs => rw [← Fintype.card_fin ν.fixedIndex, ← Finset.card_univ]
  refine Finset.card_bij (fun i _ ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt ν.fixedIndex_le⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)

/-- For `g ≥ 1`, a final type `ν : FinalType g` has fixed index `0` if and only if `ν 1 = 0`. -/
theorem fixedIndex_eq_zero_iff {ν : FinalType g} (hg : 1 ≤ g) :
    ν.fixedIndex = 0 ↔ ν 1 = 0 := by
  constructor
  · intro h0
    by_contra h1
    have hle : ν 1 ≤ 1 := ν.apply_le_self 1
    have h1eq : ν 1 = 1 := by omega
    have hmem : 1 ∈ {f | f ≤ g ∧ ∀ i ≤ f, ν i = i} := by
      refine ⟨hg, fun i hi ↦ ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · exact ν.apply_zero
      · exact h1eq
    have hge : 1 ≤ ν.fixedIndex := ν.isGreatest_fixedIndex.2 hmem
    omega
  · intro h1
    by_contra hpos
    have h1fix : ν 1 = 1 := ν.apply_eq_self_of_le_fixedIndex (Nat.pos_of_ne_zero hpos)
    omega

/-- For `g ≥ 1`, there are `2 ^ (g - 1)` final types of length `g` with fixed index `0`. -/
theorem card_finalType_fixedIndex_eq_zero (hg : 1 ≤ g) :
    #{ν : FinalType g | ν.fixedIndex = 0} = 2 ^ (g - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hg
  have hfilter :
      #{ν : FinalType (m + 1) | ν.fixedIndex = 0} =
        #{b : Fin (m + 1) → Bool | b 0 = false} := by
    refine Finset.card_bij (fun ν _ ↦ equivFinBool (m + 1) ν) ?_ ?_ ?_
    · intro ν hν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν ⊢
      rw [fixedIndex_eq_zero_iff (by omega)] at hν
      simp [equivFinBool_apply, hν]
    · intro _ _ _ _ h
      exact (equivFinBool (m + 1)).injective h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨(equivFinBool (m + 1)).symm b, ?_, (equivFinBool (m + 1)).apply_symm_apply b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fixedIndex_eq_zero_iff (by omega)]
      have h0 := congrFun ((equivFinBool (m + 1)).apply_symm_apply b) 0
      simp only [equivFinBool_apply, Fin.val_zero, apply_zero, hb, decide_eq_false_iff_not,
        not_lt, Nat.le_zero] at h0
      exact h0
  rw [hfilter, Nat.add_sub_cancel, ← Fintype.card_subtype]
  have hequiv : {b : Fin (m + 1) → Bool // b 0 = false} ≃ (Fin m → Bool) :=
    { toFun := fun ⟨b, _⟩ i ↦ b i.succ
      invFun := fun c ↦ ⟨Fin.cons false c, Fin.cons_zero _ _⟩
      left_inv := fun ⟨b, hb⟩ ↦ by
        ext i
        exact Fin.cases (by simpa using hb.symm) (fun _ ↦ by simp) i
      right_inv := fun c ↦ by ext j; simp }
  rw [Fintype.card_congr hequiv]
  simp

end FixedIndex

end FinalType

/-! ### Decreasingly sorted parts of a partition -/

/-- The decreasingly sorted list of parts of an integer partition `δ`. -/
def sortedParts {k : ℕ} (δ : k.Partition) : List ℕ :=
  δ.parts.sort (· ≥ ·)

theorem sortedParts_def {k : ℕ} (δ : k.Partition) :
    sortedParts δ = δ.parts.sort (· ≥ ·) := by
  rfl

@[simp]
theorem sortedParts_sum {k : ℕ} (δ : k.Partition) : (sortedParts δ).sum = k :=
  δ.sum_sort_parts

@[simp]
theorem sortedParts_length {k : ℕ} (δ : k.Partition) :
    (sortedParts δ).length = δ.parts.card :=
  Multiset.length_sort _

/-- Every entry of `sortedParts δ` is positive. -/
theorem sortedParts_pos {k : ℕ} (δ : k.Partition) {x : ℕ} (hx : x ∈ sortedParts δ) : 0 < x :=
  δ.parts_pos ((Multiset.mem_sort _).mp hx)

/-- The list `sortedParts δ` is pairwise non-increasing (`List.Pairwise (· ≥ ·)`). -/
theorem sortedParts_pairwise {k : ℕ} (δ : k.Partition) :
    (sortedParts δ).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort δ.parts (· ≥ ·)

/-- Indexing into `sortedParts δ` with default `0` is antitone on `ℕ`. -/
theorem sortedParts_antitone {k : ℕ} (δ : k.Partition) :
    Antitone (fun i ↦ (sortedParts δ).getD i 0) := by
  have hp := sortedParts_pairwise δ
  refine antitone_nat_of_succ_le fun i ↦ ?_
  by_cases hi1 : i + 1 < (sortedParts δ).length
  · have hi : i < (sortedParts δ).length := Nat.lt_of_succ_lt hi1
    rw [List.getD_eq_getElem (hn := hi), List.getD_eq_getElem (hn := hi1)]
    exact List.Pairwise.rel_getElem_of_lt hi hi1 hp (Nat.lt_succ_self i)
  · rw [List.getD_eq_default (hn := Nat.le_of_not_lt hi1)]
    exact Nat.zero_le _

@[simp]
theorem coe_sortedParts {k : ℕ} (δ : k.Partition) :
    ((sortedParts δ : List ℕ) : Multiset ℕ) = δ.parts :=
  Multiset.sort_eq _ _

@[simp]
theorem sortedParts_eq_nil_iff {k : ℕ} {δ : k.Partition} :
    sortedParts δ = [] ↔ k = 0 := by
  refine ⟨fun h ↦ by simpa [h] using (sortedParts_sum δ).symm, ?_⟩
  rintro rfl
  exact List.eq_nil_of_length_eq_zero (by simp)

/-! ### Partition associated to a final type -/

/-- The `i`-th iterate difference `δ_ν(i + 1) = ν^[i] g - ν^[i + 1] g` of a final type `ν`.
Using `0`-based indexing in Lean shifts the paper's `1`-based `δ_ν(i) = ν^{i-1}(g) - ν^i(g)`. -/
def deltaDiff {g : ℕ} (ν : FinalType g) (i : ℕ) : ℕ :=
  ν^[i] g - ν^[i + 1] g

theorem deltaDiff_def {g : ℕ} (ν : FinalType g) (i : ℕ) :
    deltaDiff ν i = ν^[i] g - ν^[i + 1] g := by
  rfl

private theorem sub_apply_antitone {g : ℕ} (ν : FinalType g) {a b : ℕ} (hab : a ≤ b) :
    a - ν a ≤ b - ν b := by
  have h1 : ν b ≤ ν a + (b - a) := by
    simpa [Nat.add_sub_of_le hab] using ν.apply_add_le a (b - a)
  have h2 : ν a ≤ a := ν.apply_le_self a
  omega

/-- The iterate differences `i ↦ deltaDiff ν i` form a non-increasing sequence. -/
theorem deltaDiff_antitone {g : ℕ} (ν : FinalType g) : Antitone (deltaDiff ν) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  have h := sub_apply_antitone ν (ν.iterate_antitone g (Nat.le_succ i))
  simpa [deltaDiff_def, Function.iterate_succ_apply'] using h

/-- Telescoping sum of `deltaDiff ν` over `Finset.range k`. -/
theorem sum_deltaDiff_range {g : ℕ} (ν : FinalType g) (k : ℕ) :
    ∑ i ∈ Finset.range k, deltaDiff ν i = g - ν^[k] g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, deltaDiff_def]
    have h1 : ν^[k + 1] g ≤ ν^[k] g := ν.iterate_antitone g (Nat.le_succ k)
    have h2 : ν^[k] g ≤ g := ν.iterate_le_self k g
    omega

private theorem list_sum_map_range (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- Above `g`, all iterate differences vanish. -/
theorem deltaDiff_eq_zero_of_ge {g : ℕ} (ν : FinalType g) {i : ℕ} (hi : g ≤ i) :
    deltaDiff ν i = 0 := by
  rw [deltaDiff_def, ν.iterate_eq_fixedIndex_of_ge_g hi,
    ν.iterate_eq_fixedIndex_of_ge_g (by omega), Nat.sub_self]

/-- The partition `δ_ν` of `g - ν.fixedIndex` associated to `ν : FinalType g`, whose parts are
the nonzero differences `deltaDiff ν i` for `i < g`. -/
def deltaOfFinalType {g : ℕ} (ν : FinalType g) : (g - ν.fixedIndex).Partition :=
  Nat.Partition.ofSums (g - ν.fixedIndex) ((List.range g).map (deltaDiff ν))
    (by rw [Multiset.sum_coe, list_sum_map_range, sum_deltaDiff_range, FinalType.fixedIndex_def])

/-- Explicit multiset of parts of `deltaOfFinalType ν` as nonzero iterate differences. -/
theorem deltaOfFinalType_parts {g : ℕ} (ν : FinalType g) :
    (deltaOfFinalType ν).parts =
      (((List.range g).map (deltaDiff ν)).filter (· ≠ 0) : List ℕ) := by
  simp [deltaOfFinalType, Nat.Partition.ofSums]

private theorem list_pairwise_ge_map_antitone {f : ℕ → ℕ} (hf : Antitone f) (k : ℕ) :
    ((List.range k).map f).Pairwise (· ≥ ·) := by
  rw [List.pairwise_map]
  exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
    simp only [List.getElem_range]
    exact hf (Nat.le_of_lt hij)

private theorem sort_ge_eq_self_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self (r := (· ≥ ·)) hl

/-- The decreasingly sorted parts of `deltaOfFinalType ν` are precisely the positive values
`(List.range g).map (deltaDiff ν)` in index order. -/
theorem sortedParts_deltaOfFinalType {g : ℕ} (ν : FinalType g) :
    sortedParts (deltaOfFinalType ν) = ((List.range g).map (deltaDiff ν)).filter (· ≠ 0) := by
  rw [sortedParts_def, deltaOfFinalType_parts]
  exact sort_ge_eq_self_of_pairwise
    ((list_pairwise_ge_map_antitone (deltaDiff_antitone ν) g).sublist List.filter_sublist)

private theorem take_pos_eq_filter_prefix (f : ℕ → ℕ) (g n : ℕ)
    (hn : n ≤ g) (hpos : ∀ i < n, 0 < f i) (hzero : ∀ i, n ≤ i → i < g → f i = 0) :
    ((List.range g).map f).filter (· ≠ 0) = (List.range n).map f := by
  have hsplit : List.range g = List.range n ++ (List.range (g - n)).map (n + ·) := by
    conv_lhs => rw [← Nat.add_sub_of_le hn]
    exact List.range_add
  rw [hsplit, List.map_append, List.filter_append]
  have hleft : ((List.range n).map f).filter (· ≠ 0) = (List.range n).map f := by
    rw [List.filter_eq_self]
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact bne_iff_ne.mpr (hpos i (List.mem_range.mp hi)).ne'
  have hright : (((List.range (g - n)).map (n + ·)).map f).filter (· ≠ 0) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    rcases List.mem_map.mp hj with ⟨t, ht, rfl⟩
    have htg := List.mem_range.mp ht
    simp [hzero (n + t) (by omega) (by omega)]
  rw [hleft, hright, List.append_nil]

/-- `deltaDiff ν i = 0` if and only if `ν^[i] g = ν.fixedIndex`. -/
theorem deltaDiff_eq_zero_iff {g : ℕ} (ν : FinalType g) (i : ℕ) :
    deltaDiff ν i = 0 ↔ ν^[i] g = ν.fixedIndex := by
  constructor
  · intro h0
    have hle : ν^[i + 1] g ≤ ν^[i] g := ν.iterate_antitone g (Nat.le_succ i)
    have heq : ν^[i] g = ν^[i + 1] g := by rw [deltaDiff_def] at h0; omega
    have hfix : ν (ν^[i] g) = ν^[i] g := by
      rw [← Function.iterate_succ_apply' ν i g]
      exact heq.symm
    have hmem : ν^[i] g ∈ {f | f ≤ g ∧ ∀ j ≤ f, ν j = j} :=
      ⟨ν.iterate_le_self i g, fun _ hj ↦ ν.apply_eq_self_of_fixed hfix hj⟩
    exact le_antisymm (ν.isGreatest_fixedIndex.2 hmem) (ν.fixedIndex_le_iterate i)
  · intro h
    rw [deltaDiff_def, h, ν.iterate_eq_fixedIndex_of_le h.le (Nat.le_succ i), Nat.sub_self]

/-- The length (number of parts) of `deltaOfFinalType ν` is at most `n` if and only if
`ν^[n] g = ν.fixedIndex`. -/
theorem length_deltaOfFinalType_le_iff {g : ℕ} (ν : FinalType g) (n : ℕ) :
    (deltaOfFinalType ν).parts.card ≤ n ↔ ν^[n] g = ν.fixedIndex := by
  rw [← sortedParts_length, sortedParts_deltaOfFinalType]
  constructor
  · intro hlen
    rcases le_or_gt g n with hgn | hng
    · exact ν.iterate_eq_fixedIndex_of_ge_g hgn
    · by_contra hne
      have hpos : ∀ i ≤ n, deltaDiff ν i ≠ 0 := fun i hi h0 ↦
        hne (ν.iterate_eq_fixedIndex_of_le ((deltaDiff_eq_zero_iff ν i).mp h0).le hi)
      have hsub : (List.range (n + 1)).map (deltaDiff ν) <+
          (((List.range g).map (deltaDiff ν)).filter (· ≠ 0)) := by
        have hf := ((List.range_sublist.mpr hng).map (deltaDiff ν)).filter (· ≠ 0)
        rwa [List.filter_eq_self.mpr] at hf
        intro x hx
        rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
        exact bne_iff_ne.mpr (hpos i (Nat.lt_succ_iff.mp (List.mem_range.mp hi)))
      have hlt := hsub.length_le
      simp only [List.length_map, List.length_range] at hlt
      omega
  · intro hfix
    have hsub : (((List.range g).map (deltaDiff ν)).filter (· ≠ 0)) <+
        (List.range (min g n)).map (deltaDiff ν) := by
      have hsplit : List.range g =
          List.range (min g n) ++ (List.range (g - min g n)).map (min g n + ·) := by
        conv_lhs => rw [← Nat.add_sub_of_le (Nat.min_le_left g n)]
        exact List.range_add
      rw [hsplit, List.map_append, List.filter_append]
      have hright :
          ((((List.range (g - min g n)).map (min g n + ·)).map (deltaDiff ν)).filter
            (· ≠ 0)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
        rcases List.mem_map.mp hj with ⟨t, ht, rfl⟩
        have hlt_g : min g n + t < g := by
          have := List.mem_range.mp ht
          omega
        have hjfix : ν^[min g n + t] g = ν.fixedIndex := by
          rcases le_or_gt g n with hgn | hng
          · exact ν.iterate_eq_fixedIndex_of_ge_g (by omega)
          · exact ν.iterate_eq_fixedIndex_of_le hfix.le (by omega)
        simp [(deltaDiff_eq_zero_iff ν _).mpr hjfix]
      rw [hright, List.append_nil]
      exact List.filter_sublist
    have hle := hsub.length_le
    simp only [List.length_map, List.length_range] at hle
    exact hle.trans (Nat.min_le_right g n)

/-- If `(deltaOfFinalType ν).parts.card = m`, then `sortedParts (deltaOfFinalType ν)` is
`(List.range m).map (deltaDiff ν)`. -/
theorem sortedParts_deltaOfFinalType_eq_map_range {g : ℕ} (ν : FinalType g) :
    sortedParts (deltaOfFinalType ν) =
      (List.range (deltaOfFinalType ν).parts.card).map (deltaDiff ν) := by
  set m := (deltaOfFinalType ν).parts.card
  have hm_le_g : m ≤ g := (deltaOfFinalType ν).card_parts_le.trans (Nat.sub_le g _)
  have hm_fix : ν^[m] g = ν.fixedIndex := (length_deltaOfFinalType_le_iff ν m).mp le_rfl
  have hzero : ∀ i, m ≤ i → i < g → deltaDiff ν i = 0 := fun i hmi _ ↦
    (deltaDiff_eq_zero_iff ν i).mpr (ν.iterate_eq_fixedIndex_of_le hm_fix.le hmi)
  have hpos : ∀ i < m, 0 < deltaDiff ν i := by
    intro i hi
    by_contra h0
    have hifix := (deltaDiff_eq_zero_iff ν i).mp (Nat.eq_zero_of_not_pos h0)
    have hle : m ≤ i := (length_deltaOfFinalType_le_iff ν i).mpr hifix
    omega
  rw [sortedParts_deltaOfFinalType]
  exact take_pos_eq_filter_prefix (deltaDiff ν) g m hm_le_g hpos hzero

/-! ### Relation `HasPartitionWith` and checkpoint characterization -/

/-- `HasPartitionWith g f δ ν` states that the final type `ν : FinalType g` has fixed index `f`
and associated partition `δ : (g - f).Partition`. -/
def HasPartitionWith (g f : ℕ) (δ : (g - f).Partition) (ν : FinalType g) : Prop :=
  ν.fixedIndex = f ∧ (deltaOfFinalType ν).parts = δ.parts

theorem hasPartitionWith_def (g f : ℕ) (δ : (g - f).Partition) (ν : FinalType g) :
    HasPartitionWith g f δ ν ↔ ν.fixedIndex = f ∧ (deltaOfFinalType ν).parts = δ.parts :=
  Iff.rfl

/-- Decidable predicate instance for `HasPartitionWith g f δ`. -/
instance instDecidablePredHasPartitionWith (g f : ℕ) (δ : (g - f).Partition) :
    DecidablePred (HasPartitionWith g f δ) := fun ν ↦
  inferInstanceAs (Decidable (ν.fixedIndex = f ∧ (deltaOfFinalType ν).parts = δ.parts))

/-- `HasPartitionWith` expressed via equality of `sortedParts`. -/
theorem hasPartitionWith_iff_sortedParts {g f : ℕ} {δ : (g - f).Partition} {ν : FinalType g} :
    HasPartitionWith g f δ ν ↔
      ν.fixedIndex = f ∧ sortedParts (deltaOfFinalType ν) = sortedParts δ := by
  rw [hasPartitionWith_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by simp [sortedParts_def, h], fun h ↦ ?_⟩
  simpa [coe_sortedParts] using congrArg ((↑) : List ℕ → Multiset ℕ) h

/-- Characterization of `HasPartitionWith g f δ ν` for `f ≤ g`: `ν` realizes `(f, δ)` if and only
if `ν i = i` for all `i ≤ f` and `ν` sends each suffix-sum checkpoint
`f + ((sortedParts δ).drop j).sum` to the next suffix-sum checkpoint
`f + ((sortedParts δ).drop (j + 1)).sum`. -/
theorem hasPartitionWith_iff {g f : ℕ} (hf : f ≤ g) (δ : (g - f).Partition) (ν : FinalType g) :
    HasPartitionWith g f δ ν ↔
      (∀ i ≤ f, ν i = i) ∧
        ∀ j : Fin (sortedParts δ).length,
          ν (f + ((sortedParts δ).drop j.val).sum) =
            f + ((sortedParts δ).drop (j.val + 1)).sum := by
  rw [hasPartitionWith_iff_sortedParts]
  set L := sortedParts δ
  have hLsum : L.sum = g - f := sortedParts_sum δ
  constructor
  · rintro ⟨hfix, hsort⟩
    refine ⟨fun i hi ↦ ν.apply_eq_self_of_le_fixedIndex (hfix ▸ hi), ?_⟩
    have hm : (deltaOfFinalType ν).parts.card = L.length := by
      simpa [sortedParts_length] using congrArg List.length hsort
    have hmap : L = (List.range L.length).map (deltaDiff ν) := by
      have h1 := sortedParts_deltaOfFinalType_eq_map_range ν
      rw [hsort, hm] at h1
      exact h1
    have hdrop_sum : ∀ k ≤ L.length, f + (L.drop k).sum = ν^[k] g := by
      intro k hk
      have htot : (L.take k).sum + (L.drop k).sum = g - f := by
        rw [← hLsum, List.sum_take_add_sum_drop]
      have htake : (L.take k).sum = g - ν^[k] g := by
        have htk : L.take k = (List.range k).map (deltaDiff ν) := by
          rw [hmap, ← List.map_take, List.take_range, Nat.min_eq_left hk]
        rw [htk, list_sum_map_range, sum_deltaDiff_range]
      have hge : f ≤ ν^[k] g := hfix ▸ ν.fixedIndex_le_iterate k
      have hle : ν^[k] g ≤ g := ν.iterate_le_self k g
      omega
    intro ⟨j, hj⟩
    rw [hdrop_sum j hj.le, hdrop_sum (j + 1) hj, Function.iterate_succ_apply']
  · rintro ⟨hfix_le, hchk⟩
    have hiter : ∀ k ≤ L.length, ν^[k] g = f + (L.drop k).sum := by
      intro k hk
      induction k with
      | zero => simp only [Function.iterate_zero_apply, List.drop_zero, hLsum]; omega
      | succ k ih =>
        have hklt : k < L.length := Nat.lt_of_succ_le hk
        rw [Function.iterate_succ_apply', ih hklt.le, hchk ⟨k, hklt⟩]
    have hiter_end : ν^[L.length] g = f := by simpa using hiter L.length le_rfl
    have hlen_le_g : L.length ≤ g :=
      (sortedParts_length δ).trans_le (δ.card_parts_le.trans (Nat.sub_le g f))
    have hfix : ν.fixedIndex = f := by
      apply le_antisymm
      · calc
          ν.fixedIndex = ν^[g] g := ν.fixedIndex_def
          _ ≤ ν^[L.length] g := ν.iterate_antitone g hlen_le_g
          _ = f := hiter_end
      · exact ν.isGreatest_fixedIndex.2 ⟨hf, hfix_le⟩
    refine ⟨hfix, ?_⟩
    have hdiff : ∀ k (hk : k < L.length), deltaDiff ν k = L[k] := by
      intro k hk
      rw [deltaDiff_def, hiter k hk.le, hiter (k + 1) hk, List.drop_eq_getElem_cons hk,
        List.sum_cons]
      omega
    have hpos : ∀ k < L.length, 0 < deltaDiff ν k := fun k hk ↦ by
      rw [hdiff k hk]
      exact sortedParts_pos δ (List.getElem_mem hk)
    have hzero : ∀ i, L.length ≤ i → i < g → deltaDiff ν i = 0 := fun i hi _ ↦
      (deltaDiff_eq_zero_iff ν i).mpr (ν.iterate_eq_fixedIndex_of_le (hfix ▸ hiter_end.le) hi)
    rw [sortedParts_deltaOfFinalType,
      take_pos_eq_filter_prefix (deltaDiff ν) g L.length hlen_le_g hpos hzero]
    exact List.ext_getElem (by simp) fun k _ hk₂ ↦ by simp [hdiff k hk₂]

/-! ### Product of adjacent binomial coefficients -/

/-- For a list `l = [d₀, d₁, ..., d_{n-1}]`, `prodAdjChoose l` is the product
`∏ i ∈ range (n - 1), (dᵢ).choose (dᵢ₊₁)`. For lists of length `0` or `1`, this equals `1`. -/
def prodAdjChoose (l : List ℕ) : ℕ :=
  ∏ i ∈ Finset.range (l.length - 1), (l.getD i 0).choose (l.getD (i + 1) 0)

theorem prodAdjChoose_def (l : List ℕ) :
    prodAdjChoose l =
      ∏ i ∈ Finset.range (l.length - 1), (l.getD i 0).choose (l.getD (i + 1) 0) := by
  rfl

@[simp]
theorem prodAdjChoose_nil : prodAdjChoose [] = 1 := by
  simp [prodAdjChoose]

@[simp]
theorem prodAdjChoose_singleton (a : ℕ) : prodAdjChoose [a] = 1 := by
  simp [prodAdjChoose]

@[simp]
theorem prodAdjChoose_cons_cons (a b : ℕ) (t : List ℕ) :
    prodAdjChoose (a :: b :: t) = a.choose b * prodAdjChoose (b :: t) := by
  simp only [prodAdjChoose, List.length_cons, Nat.add_sub_cancel]
  rw [Finset.prod_range_succ', mul_comm]
  simp

/-- Appending a single element `b` to a nonempty list ending in `a` multiplies `prodAdjChoose`
by `a.choose b`. -/
theorem prodAdjChoose_append_singleton {l : List ℕ} {a b : ℕ} (hl : l ≠ [])
    (hlast : l.getLast hl = a) :
    prodAdjChoose (l ++ [b]) = prodAdjChoose l * a.choose b := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      subst hlast
      simp
    | cons y ys =>
      have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
      have hstep := ih hne (by simpa [List.getLast_cons hne] using hlast)
      simp only [List.cons_append] at hstep ⊢
      rw [prodAdjChoose_cons_cons, prodAdjChoose_cons_cons, hstep, mul_assoc]

/-! ### Counting final types realizing a fixed partition -/

section Counting

private def partialStepCount {k : ℕ} (S : Finset (Fin k)) (t : ℕ) : ℕ :=
  #{i ∈ S | i.val < t}

private theorem partialStepCount_zero {k : ℕ} (S : Finset (Fin k)) :
    partialStepCount S 0 = 0 := by
  simp [partialStepCount]

private theorem partialStepCount_full {k : ℕ} (S : Finset (Fin k)) :
    partialStepCount S k = S.card := by
  simp only [partialStepCount]
  refine congrArg Finset.card ?_
  ext i
  simp

private theorem partialStepCount_succ {k : ℕ} (S : Finset (Fin k)) {t : ℕ} (ht : t < k) :
    partialStepCount S (t + 1) =
      partialStepCount S t + if (⟨t, ht⟩ : Fin k) ∈ S then 1 else 0 := by
  simp only [partialStepCount]
  by_cases hmem : (⟨t, ht⟩ : Fin k) ∈ S
  · have hfilter :
        {i ∈ S | i.val < t + 1} = insert (⟨t, ht⟩ : Fin k) {i ∈ S | i.val < t} := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.mk.injEq]
      refine ⟨fun ⟨hS, hjlt⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjlt) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hS, hlt⟩
      · rintro (rfl | ⟨hS, hlt⟩)
        · exact ⟨hmem, Nat.lt_succ_self j⟩
        · exact ⟨hS, Nat.lt_succ_of_lt hlt⟩
    rw [hfilter, Finset.card_insert_of_notMem (by simp)]
    simp [hmem]
  · have hfilter : {i ∈ S | i.val < t + 1} = {i ∈ S | i.val < t} := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hS, hjlt⟩ ↦ ⟨hS, ?_⟩, fun ⟨hS, hjlt⟩ ↦ ⟨hS, Nat.lt_succ_of_lt hjlt⟩⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjlt) with rfl | hlt
      · exact False.elim (hmem hS)
      · exact hlt
    rw [hfilter]
    simp [hmem]

private def extendFinalTypeFun (a k : ℕ) (μ : FinalType a) (S : Finset (Fin k)) (i : ℕ) : ℕ :=
  if i ≤ a then μ i else μ a + partialStepCount S (min (i - a) k)

private theorem extendFinalTypeFun_le (a k : ℕ) (μ : FinalType a) (S : Finset (Fin k))
    {i : ℕ} (hi : i ≤ a) : extendFinalTypeFun a k μ S i = μ i := by
  simp [extendFinalTypeFun, hi]

private theorem extendFinalTypeFun_gt (a k : ℕ) (μ : FinalType a) (S : Finset (Fin k))
    {i : ℕ} (hi : a < i) :
    extendFinalTypeFun a k μ S i = μ a + partialStepCount S (min (i - a) k) := by
  simp [extendFinalTypeFun, Nat.not_le_of_gt hi]

private theorem extendFinalTypeFun_const_above (a k : ℕ) (μ : FinalType a) (S : Finset (Fin k))
    {i : ℕ} (hi : a + k ≤ i) :
    extendFinalTypeFun a k μ S i = extendFinalTypeFun a k μ S (a + k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Nat.add_zero] at hi ⊢
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · rw [extendFinalTypeFun_gt _ _ _ _ hlt, extendFinalTypeFun_le _ _ _ _ le_rfl]
      simp [partialStepCount_zero]
  · rw [extendFinalTypeFun_gt _ _ _ _ (by omega : a < i),
      extendFinalTypeFun_gt _ _ _ _ (by omega : a < a + k)]
    have hm1 : min (i - a) k = k := by omega
    have hm2 : min (a + k - a) k = k := by omega
    rw [hm1, hm2]

private def extendFinalType (a k : ℕ) (μ : FinalType a) (S : Finset (Fin k)) :
    FinalType (a + k) :=
  FinalType.ofFun (extendFinalTypeFun a k μ S) (by simp [extendFinalTypeFun]) fun i hi ↦ by
    rcases lt_or_ge i a with hia | hai
    · rw [extendFinalTypeFun_le _ _ _ _ hia.le, extendFinalTypeFun_le _ _ _ _ hia]
      exact ⟨μ.mono (Nat.le_succ i), μ.step_le_one i⟩
    · rcases eq_or_lt_of_le hai with rfl | hlt
      · have hkpos : 0 < k := by omega
        rw [extendFinalTypeFun_le _ _ _ _ le_rfl,
          extendFinalTypeFun_gt _ _ _ _ (Nat.lt_succ_self a)]
        have hmin : min (a + 1 - a) k = 1 := by omega
        have hstep := partialStepCount_succ S hkpos
        rw [partialStepCount_zero, zero_add] at hstep
        rw [hmin, hstep]
        split_ifs <;> omega
      · rw [extendFinalTypeFun_gt _ _ _ _ hlt,
          extendFinalTypeFun_gt _ _ _ _ (Nat.lt_succ_of_lt hlt)]
        have htk : i - a < k := by omega
        have hmin1 : min (i - a) k = i - a := Nat.min_eq_left htk.le
        have hmin2 : min (i + 1 - a) k = i - a + 1 := by omega
        rw [hmin1, hmin2, partialStepCount_succ S htk]
        split_ifs <;> omega

private theorem extendFinalType_apply_le (a k : ℕ) (μ : FinalType a) (S : Finset (Fin k))
    {i : ℕ} (hi : i ≤ a) : extendFinalType a k μ S i = μ i := by
  rw [extendFinalType, FinalType.ofFun_apply_of_const_above (g := a + k)
    (extendFinalTypeFun a k μ S) _ _ (fun _ h ↦ extendFinalTypeFun_const_above _ _ _ _ h)]
  exact extendFinalTypeFun_le a k μ S hi

private theorem extendFinalType_apply_gt (a k : ℕ) (μ : FinalType a) (S : Finset (Fin k))
    {i : ℕ} (hi : a < i) :
    extendFinalType a k μ S i = μ a + partialStepCount S (min (i - a) k) := by
  rw [extendFinalType, FinalType.ofFun_apply_of_const_above (g := a + k)
    (extendFinalTypeFun a k μ S) _ _ (fun _ h ↦ extendFinalTypeFun_const_above _ _ _ _ h)]
  exact extendFinalTypeFun_gt a k μ S hi

private theorem extendFinalType_apply_end (a k : ℕ) (μ : FinalType a) (S : Finset (Fin k)) :
    extendFinalType a k μ S (a + k) = μ a + S.card := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hS : S.card = 0 := by simp [Finset.eq_empty_of_isEmpty S]
    have hend : extendFinalType a 0 μ S (a + 0) = μ a := by
      simpa using extendFinalType_apply_le a 0 μ S (i := a) le_rfl
    omega
  · rw [extendFinalType_apply_gt _ _ _ _ (by omega : a < a + k)]
    have hm : min (a + k - a) k = k := by omega
    rw [hm, partialStepCount_full]

private def restrictFinalType {a k : ℕ} (ν : FinalType (a + k)) : FinalType a :=
  FinalType.ofFun ν ν.apply_zero fun i _ ↦ ⟨ν.mono (Nat.le_succ i), ν.step_le_one i⟩

private theorem restrictFinalType_apply_le {a k : ℕ} (ν : FinalType (a + k)) {i : ℕ}
    (hi : i ≤ a) : restrictFinalType ν i = ν i :=
  FinalType.ofFun_apply_of_le _ _ _ hi

private def stepFinset (a k : ℕ) (ν : FinalType (a + k)) : Finset (Fin k) :=
  {t : Fin k | ν (a + t.val) < ν (a + t.val + 1)}

private theorem partialStepCount_stepFinset (a k : ℕ) (ν : FinalType (a + k)) :
    ∀ t ≤ k, ν (a + t) = ν a + partialStepCount (stepFinset a k ν) t := by
  intro t ht
  induction t with
  | zero => simp [partialStepCount_zero]
  | succ t ih =>
    have htk : t < k := Nat.lt_of_succ_le ht
    have hstep_cnt := partialStepCount_succ (stepFinset a k ν) htk
    have hprev := ih htk.le
    have hmono : ν (a + t) ≤ ν (a + t + 1) := ν.mono (Nat.le_succ (a + t))
    have hstep : ν (a + t + 1) ≤ ν (a + t) + 1 := ν.step_le_one (a + t)
    have hidx : a + (t + 1) = a + t + 1 := by omega
    have hmem_iff : (⟨t, htk⟩ : Fin k) ∈ stepFinset a k ν ↔ ν (a + t) < ν (a + t + 1) := by
      simp [stepFinset]
    rw [hidx, hstep_cnt]
    by_cases hlt : ν (a + t) < ν (a + t + 1)
    · have hm : (⟨t, htk⟩ : Fin k) ∈ stepFinset a k ν := hmem_iff.mpr hlt
      simp only [hm, ↓reduceIte]
      omega
    · have hm : (⟨t, htk⟩ : Fin k) ∉ stepFinset a k ν := fun h ↦ hlt (hmem_iff.mp h)
      simp only [hm, ↓reduceIte]
      omega

private theorem card_stepFinset (a k : ℕ) (ν : FinalType (a + k)) :
    (stepFinset a k ν).card = ν (a + k) - ν a := by
  have h := partialStepCount_stepFinset a k ν k le_rfl
  rw [partialStepCount_full] at h
  omega

private def splitBridgeEquiv (a k d : ℕ) (P : FinalType a → Prop) :
    {ν : FinalType (a + k) // P (restrictFinalType ν) ∧ ν (a + k) = ν a + d} ≃
      {μ : FinalType a // P μ} × (Finset.univ : Finset (Fin k)).powersetCard d where
  toFun := fun ⟨ν, hP, hend⟩ ↦
    ⟨⟨restrictFinalType ν, hP⟩,
      ⟨stepFinset a k ν, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [card_stepFinset, hend]; omega⟩⟩⟩
  invFun := fun ⟨⟨μ, hP⟩, ⟨S, hS⟩⟩ ↦
    ⟨extendFinalType a k μ S, by
      have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
      have hrestr : restrictFinalType (extendFinalType a k μ S) = μ :=
        FinalType.ext_le fun i hi ↦ by
          rw [restrictFinalType_apply_le _ hi, extendFinalType_apply_le _ _ _ _ hi]
      refine ⟨by rw [hrestr]; exact hP, ?_⟩
      rw [extendFinalType_apply_end, extendFinalType_apply_le _ _ _ _ le_rfl, hcard]⟩
  left_inv := fun ⟨ν, _, _⟩ ↦ by
    ext1
    apply FinalType.ext_le
    intro i hi
    rcases le_or_gt i a with hia | hai
    · rw [extendFinalType_apply_le _ _ _ _ hia, restrictFinalType_apply_le _ hia]
    · rw [extendFinalType_apply_gt _ _ _ _ hai, restrictFinalType_apply_le ν le_rfl]
      have htk : i - a ≤ k := by omega
      rw [Nat.min_eq_left htk]
      have h := partialStepCount_stepFinset a k ν (i - a) htk
      have hi_eq : a + (i - a) = i := by omega
      rw [hi_eq] at h
      exact h.symm
  right_inv := fun ⟨⟨μ, _⟩, ⟨S, _⟩⟩ ↦ by
    have hrestr : restrictFinalType (extendFinalType a k μ S) = μ :=
      FinalType.ext_le fun i hi ↦ by
        rw [restrictFinalType_apply_le _ hi, extendFinalType_apply_le _ _ _ _ hi]
    ext1
    · exact Subtype.ext hrestr
    · ext1
      ext ⟨t, ht⟩
      simp only [stepFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : extendFinalType a k μ S (a + t) = μ a + partialStepCount S t := by
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · rw [Nat.add_zero, extendFinalType_apply_le _ _ _ _ le_rfl, partialStepCount_zero,
            Nat.add_zero]
        · rw [extendFinalType_apply_gt _ _ _ _ (by omega : a < a + t)]
          have hm : min (a + t - a) k = t := by omega
          rw [hm]
      have h2 : extendFinalType a k μ S (a + t + 1) =
          μ a + partialStepCount S (t + 1) := by
        rw [extendFinalType_apply_gt _ _ _ _ (by omega : a < a + t + 1)]
        have hm : min (a + t + 1 - a) k = t + 1 := by omega
        rw [hm]
      rw [h1, h2, partialStepCount_succ S ht]
      by_cases hmem : (⟨t, ht⟩ : Fin k) ∈ S <;> simp [hmem]

private def castFinalType {g₁ g₂ : ℕ} (h : g₁ = g₂) : FinalType g₁ ≃ FinalType g₂ where
  toFun ν :=
    { toSeq := fun i ↦ ν.toSeq ⟨i.val, by omega⟩
      isElementarySeq' :=
        ⟨by simpa using ν.isElementarySeq.apply_zero,
         fun i ↦ ν.isElementarySeq.2 ⟨i.val, by omega⟩⟩ }
  invFun ν :=
    { toSeq := fun i ↦ ν.toSeq ⟨i.val, by omega⟩
      isElementarySeq' :=
        ⟨by simpa using ν.isElementarySeq.apply_zero,
         fun i ↦ ν.isElementarySeq.2 ⟨i.val, by omega⟩⟩ }
  left_inv ν := by cases h; cases ν; rfl
  right_inv ν := by cases h; cases ν; rfl

@[simp]
private theorem castFinalType_apply {g₁ g₂ : ℕ} (h : g₁ = g₂) (ν : FinalType g₁) (i : ℕ) :
    castFinalType h ν i = ν i := by
  subst h
  rfl

private abbrev PinnedSubtype (f : ℕ) (L : List ℕ) : Type :=
  {ν : FinalType (f + L.sum) //
    (∀ i ≤ f, ν i = i) ∧
      ∀ j, j < L.length → ν (f + (L.drop j).sum) = f + (L.drop (j + 1)).sum}

private theorem card_pinnedCheckpoints (f : ℕ) :
    ∀ L : List ℕ, Fintype.card (PinnedSubtype f L) = prodAdjChoose L
  | [] => by
    rw [prodAdjChoose_nil]
    refine Fintype.card_eq_one_iff.mpr ?_
    let ν₀ : FinalType (f + [].sum) :=
      FinalType.ofFun (fun i ↦ min i f) (by simp) fun _ _ ↦ by omega
    refine ⟨⟨ν₀, ⟨fun i hi ↦ ?_, fun j hj ↦ by simp at hj⟩⟩, ?_⟩
    · rw [FinalType.ofFun_apply_of_le _ _ _ (by simpa using hi), Nat.min_eq_left hi]
    rintro ⟨ν, hfix, _⟩
    apply Subtype.ext
    apply FinalType.ext_le
    intro i hi
    have hi' : i ≤ f := by simpa using hi
    rw [FinalType.ofFun_apply_of_le _ _ _ hi, hfix i hi', Nat.min_eq_left hi']
  | [a] => by
    rw [prodAdjChoose_singleton]
    set P : FinalType f → Prop := fun μ ↦ ∀ i ≤ f, μ i = i
    have hsum1 : f + [a].sum = f + a := by simp
    have heq :
        PinnedSubtype f [a] ≃
          {ν : FinalType (f + a) // P (restrictFinalType ν) ∧ ν (f + a) = ν f + 0} :=
      { toFun := fun ⟨ν, hfix, hchk⟩ ↦
          ⟨castFinalType hsum1 ν, by
            refine ⟨fun i hi ↦ ?_, ?_⟩
            · rw [restrictFinalType_apply_le _ hi, castFinalType_apply]
              exact hfix i hi
            · have h0 := hchk 0 (by simp)
              simp only [List.drop_zero, List.sum_singleton, List.drop_succ_cons,
                List.drop_nil, List.sum_nil, Nat.add_zero] at h0
              rw [castFinalType_apply, castFinalType_apply, h0, hfix f le_rfl, Nat.add_zero]⟩
        invFun := fun ⟨ν, hP, hend⟩ ↦
          ⟨castFinalType hsum1.symm ν, by
            have hfix : ∀ i ≤ f, ν i = i := fun i hi ↦ by
              simpa [restrictFinalType_apply_le ν hi] using hP i hi
            refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
            · rw [castFinalType_apply]
              exact hfix i hi
            · have hj0 : j = 0 := by simpa using hj
              subst hj0
              simp only [List.drop_zero, List.sum_singleton, List.drop_succ_cons,
                List.drop_nil, List.sum_nil, Nat.add_zero, castFinalType_apply]
              simpa [hfix f le_rfl] using hend⟩
        left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
        right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl) }
    rw [Fintype.card_congr (heq.trans (splitBridgeEquiv f a 0 P)), Fintype.card_prod]
    have hbase := card_pinnedCheckpoints f []
    have hbase_equiv : {μ : FinalType f // P μ} ≃ PinnedSubtype f [] :=
      { toFun := fun ⟨μ, hμ⟩ ↦
          ⟨castFinalType (by simp) μ,
            ⟨fun i hi ↦ by rw [castFinalType_apply]; exact hμ i hi, fun j hj ↦ by simp at hj⟩⟩
        invFun := fun ν ↦
          ⟨castFinalType (by simp) ν.1,
            fun i hi ↦ by rw [castFinalType_apply]; exact ν.2.1 i hi⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl) }
    rw [Fintype.card_congr hbase_equiv, hbase, prodAdjChoose_nil, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_zero_right, mul_one]
  | a :: b :: t => by
    have ih := card_pinnedCheckpoints f (b :: t)
    set s := (b :: t).sum
    set P : FinalType (f + s) → Prop := fun μ ↦
      (∀ i ≤ f, μ i = i) ∧
        ∀ j, j < (b :: t).length →
          μ (f + ((b :: t).drop j).sum) = f + ((b :: t).drop (j + 1)).sum
    have hsum_eq : f + (a :: b :: t).sum = (f + s) + a := by
      simp only [List.sum_cons, s]; omega
    have hdrop_le : ∀ j, ((b :: t).drop j).sum ≤ s := fun j ↦
      (List.drop_sublist j (b :: t)).sum_le_sum fun _ _ ↦ Nat.zero_le _
    have hequiv :
        PinnedSubtype f (a :: b :: t) ≃
          {ν : FinalType ((f + s) + a) //
            P (restrictFinalType ν) ∧ ν ((f + s) + a) = ν (f + s) + b} :=
      { toFun := fun ⟨ν, hfix, hchk⟩ ↦
          ⟨castFinalType hsum_eq ν, by
            have hP : P (restrictFinalType (castFinalType hsum_eq ν)) := by
              refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
              · rw [restrictFinalType_apply_le _ (by omega), castFinalType_apply]
                exact hfix i hi
              · have hle : f + ((b :: t).drop j).sum ≤ f + s :=
                  Nat.add_le_add_left (hdrop_le j) f
                rw [restrictFinalType_apply_le _ hle, castFinalType_apply]
                simpa using hchk (j + 1) (Nat.succ_lt_succ hj)
            refine ⟨hP, ?_⟩
            have h0 := hchk 0 (by simp)
            have h1 := hchk 1 (by simp)
            simp only [List.drop_zero, List.drop_succ_cons, List.sum_cons] at h0 h1
            rw [castFinalType_apply, castFinalType_apply]
            have htop : (f + s) + a = f + (a + (b + t.sum)) := by
              simp only [List.sum_cons, s]; omega
            calc
              ν ((f + s) + a) = ν (f + (a + (b + t.sum))) := congrArg ν htop
              _ = f + (b + t.sum) := h0
              _ = (f + t.sum) + b := by omega
              _ = ν (f + s) + b := by rw [← h1]; rfl⟩
        invFun := fun ⟨ν, hP, hend⟩ ↦
          ⟨castFinalType hsum_eq.symm ν, by
            refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
            · rw [castFinalType_apply, ← restrictFinalType_apply_le ν (by omega)]
              exact hP.1 i hi
            · cases j with
              | zero =>
                simp only [List.drop_zero, List.drop_succ_cons, castFinalType_apply]
                have h1 := hP.2 0 (by simp)
                simp only [List.drop_zero, List.drop_succ_cons] at h1
                rw [restrictFinalType_apply_le ν le_rfl] at h1
                calc
                  ν (f + (a :: b :: t).sum) = ν ((f + s) + a) := congrArg ν hsum_eq
                  _ = ν (f + s) + b := hend
                  _ = (f + t.sum) + b := by rw [h1]
                  _ = f + (b :: t).sum := by simp only [List.sum_cons]; omega
              | succ j =>
                have hj' : j < (b :: t).length := Nat.lt_of_succ_lt_succ hj
                simp only [List.drop_succ_cons, castFinalType_apply]
                have hle : f + ((b :: t).drop j).sum ≤ f + s :=
                  Nat.add_le_add_left (hdrop_le j) f
                rw [← restrictFinalType_apply_le ν hle]
                exact hP.2 j hj'⟩
        left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
        right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl) }
    rw [Fintype.card_congr (hequiv.trans (splitBridgeEquiv (f + s) a b P)),
      Fintype.card_prod, ih, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, prodAdjChoose_cons_cons, mul_comm]

/-- For `f ≤ g` and any partition `δ` of `g - f`, the number of final types `ν : FinalType g`
having fixed index `f` and associated partition `δ` equals `prodAdjChoose (sortedParts δ)`. -/
theorem card_hasPartitionWith {g f : ℕ} (hf : f ≤ g) (δ : (g - f).Partition) :
    #{ν : FinalType g | HasPartitionWith g f δ ν} = prodAdjChoose (sortedParts δ) := by
  rw [← Fintype.card_subtype]
  set L := sortedParts δ
  have hg_eq : g = f + L.sum := by
    have hs : L.sum = g - f := sortedParts_sum δ
    omega
  have hequiv : {ν : FinalType g // HasPartitionWith g f δ ν} ≃ PinnedSubtype f L :=
    { toFun := fun ⟨ν, hν⟩ ↦
        ⟨castFinalType hg_eq ν, by
          have hc := (hasPartitionWith_iff hf δ ν).mp hν
          refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
          · rw [castFinalType_apply]; exact hc.1 i hi
          · rw [castFinalType_apply]; exact hc.2 ⟨j, hj⟩⟩
      invFun := fun ⟨ν, hfix, hchk⟩ ↦
        ⟨castFinalType hg_eq.symm ν, by
          rw [hasPartitionWith_iff hf δ]
          refine ⟨fun i hi ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
          · rw [castFinalType_apply]; exact hfix i hi
          · rw [castFinalType_apply]; exact hchk j hj⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl) }
  rw [Fintype.card_congr hequiv]
  exact card_pinnedCheckpoints f L

/-- Summing `prodAdjChoose (sortedParts δ)` over all integer partitions `δ` of `g ≥ 1` yields
`2 ^ (g - 1)`. -/
theorem sum_partition_prodAdjChoose {g : ℕ} (hg : 1 ≤ g) :
    ∑ δ : g.Partition, prodAdjChoose (sortedParts δ) = 2 ^ (g - 1) := by
  rw [← FinalType.card_finalType_fixedIndex_eq_zero hg]
  have hpart : ∀ δ : g.Partition,
      prodAdjChoose (sortedParts δ) = #{ν : FinalType g | HasPartitionWith g 0 δ ν} :=
    fun δ ↦ (card_hasPartitionWith (Nat.zero_le g) δ).symm
  simp_rw [hpart]
  have hfib :
      ({ν : FinalType g | ν.fixedIndex = 0} : Finset (FinalType g)) =
        Finset.univ.biUnion fun δ : g.Partition ↦
          {ν : FinalType g | HasPartitionWith g 0 δ ν} := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      hasPartitionWith_def, Nat.sub_zero]
    refine ⟨fun h0 ↦ ?_, fun ⟨_, h0, _⟩ ↦ h0⟩
    refine ⟨Nat.Partition.ofSums g (deltaOfFinalType ν).parts ?_, ⟨h0, ?_⟩⟩
    · rw [(deltaOfFinalType ν).parts_sum, h0, Nat.sub_zero]
    · simp only [Nat.Partition.ofSums_parts]
      exact (Multiset.filter_eq_self.mpr fun x hx ↦
        ((deltaOfFinalType ν).parts_pos hx).ne').symm
  rw [hfib, Finset.card_biUnion]
  intro δ₁ _ δ₂ _ hne
  refine Finset.disjoint_left.mpr fun ν h₁ h₂ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasPartitionWith_def] at h₁ h₂
  exact hne (Nat.Partition.ext (h₁.2.symm.trans h₂.2))

/-! ### Uniqueness criterion for final types realizing a partition -/

private def replicateFinalTypeFun (g f d i : ℕ) : ℕ :=
  let j := min i g
  if j ≤ f then j
  else if j ≤ f + d then f
  else j - d

/-- Explicit final type realizing the rectangular partition `Multiset.replicate e d` of `g - f`:
`ν i = i` for `i ≤ f`, `ν i = f` for `f ≤ i ≤ f + d`, and `ν i = i - d` for `f + d ≤ i ≤ g`. -/
def uniqueFinalTypeOfReplicate (g f d : ℕ) : FinalType g :=
  FinalType.ofFun (replicateFinalTypeFun g f d) (by simp [replicateFinalTypeFun]) fun i hi ↦ by
    have hj1 : min i g = i := Nat.min_eq_left hi.le
    have hj2 : min (i + 1) g = i + 1 := Nat.min_eq_left hi
    simp only [replicateFinalTypeFun, hj1, hj2]
    split_ifs <;> omega

/-- Piecewise evaluation of `uniqueFinalTypeOfReplicate g f d` on `{0, ..., f}`. -/
theorem uniqueFinalTypeOfReplicate_apply_of_le_f {g f d i : ℕ} (hf : f ≤ g) (hi : i ≤ f) :
    uniqueFinalTypeOfReplicate g f d i = i := by
  rw [uniqueFinalTypeOfReplicate, FinalType.ofFun_apply_of_le _ _ _ (hi.trans hf)]
  simp only [replicateFinalTypeFun, Nat.min_eq_left (hi.trans hf), hi, ↓reduceIte]

/-- On `[f, f + d] ∩ [0, g]`, `uniqueFinalTypeOfReplicate g f d` takes the constant value `f`. -/
theorem uniqueFinalTypeOfReplicate_apply_of_between {g f d i : ℕ} (hig : i ≤ g)
    (hfi : f ≤ i) (hid : i ≤ f + d) :
    uniqueFinalTypeOfReplicate g f d i = f := by
  rw [uniqueFinalTypeOfReplicate, FinalType.ofFun_apply_of_le _ _ _ hig]
  simp only [replicateFinalTypeFun, Nat.min_eq_left hig]
  split_ifs <;> omega

/-- On `[f + d, g]`, `uniqueFinalTypeOfReplicate g f d i = i - d`. -/
theorem uniqueFinalTypeOfReplicate_apply_of_ge_add {g f d i : ℕ} (hig : i ≤ g)
    (hid : f + d ≤ i) :
    uniqueFinalTypeOfReplicate g f d i = i - d := by
  rw [uniqueFinalTypeOfReplicate, FinalType.ofFun_apply_of_le _ _ _ hig]
  simp only [replicateFinalTypeFun, Nat.min_eq_left hig]
  split_ifs <;> omega

private theorem sort_ge_replicate (e d : ℕ) :
    (Multiset.replicate e d).sort (· ≥ ·) = List.replicate e d := by
  rw [← Multiset.coe_replicate]
  exact sort_ge_eq_self_of_pairwise (List.pairwise_replicate.mpr (Or.inr le_rfl))

/-- When `δ : (g - f).Partition` has `δ.parts = Multiset.replicate e d` with `d > 0` and
`f ≤ g`, `uniqueFinalTypeOfReplicate g f d` realizes `(f, δ)`. -/
theorem hasPartitionWith_uniqueFinalTypeOfReplicate {g f d e : ℕ} (hf : f ≤ g)
    {δ : (g - f).Partition} (hd : 0 < d) (hparts : δ.parts = Multiset.replicate e d) :
    HasPartitionWith g f δ (uniqueFinalTypeOfReplicate g f d) := by
  have hsort : sortedParts δ = List.replicate e d := by
    rw [sortedParts_def, hparts, sort_ge_replicate]
  have hde : e * d = g - f := by simpa [hparts] using δ.parts_sum
  rw [hasPartitionWith_iff hf δ]
  refine ⟨fun i hi ↦ uniqueFinalTypeOfReplicate_apply_of_le_f hf hi, ?_⟩
  rintro ⟨j, hj⟩
  change uniqueFinalTypeOfReplicate g f d (f + ((sortedParts δ).drop j).sum) =
    f + ((sortedParts δ).drop (j + 1)).sum
  rw [hsort] at hj ⊢
  simp only [List.length_replicate] at hj
  simp only [List.drop_replicate, List.sum_replicate, smul_eq_mul]
  have hle_g : f + (e - j) * d ≤ g := by
    have : (e - j) * d ≤ e * d := Nat.mul_le_mul_right d (Nat.sub_le e j)
    omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with heq | hlt
  · have hej : e - j = 1 := by omega
    have hej1 : e - (j + 1) = 0 := by omega
    rw [hej, one_mul, hej1, zero_mul, Nat.add_zero]
    have hfd_le_g : f + d ≤ g := by simpa [hej] using hle_g
    exact uniqueFinalTypeOfReplicate_apply_of_between hfd_le_g (by omega) le_rfl
  · have hsub : (e - j) * d = (e - (j + 1)) * d + d := by
      have : e - j = (e - (j + 1)) + 1 := by omega
      rw [this, Nat.add_mul, one_mul]
    rw [uniqueFinalTypeOfReplicate_apply_of_ge_add hle_g (by omega), hsub]
    omega

private theorem prodAdjChoose_eq_one_iff_of_pairwise_pos :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) → (∀ x ∈ l, 0 < x) →
      (prodAdjChoose l = 1 ↔ ∀ x ∈ l, ∀ y ∈ l, x = y)
  | [], _, _ => by simp
  | [a], _, _ => by simp
  | a :: b :: t, hp, hpos => by
    rw [List.pairwise_cons] at hp
    rcases hp with ⟨_, hp_tail⟩
    have hb_pos : 0 < b := hpos b (by simp)
    have hpos_tail : ∀ x ∈ b :: t, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
    have hmul_one : ∀ u v : ℕ, u * v = 1 ↔ u = 1 ∧ v = 1 := fun u v ↦
      ⟨fun h ↦ ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩,
        fun ⟨hu, hv⟩ ↦ by rw [hu, hv, one_mul]⟩
    have hchoose_one : a.choose b = 1 ↔ a = b := by rw [Nat.choose_eq_one_iff]; omega
    rw [prodAdjChoose_cons_cons, hmul_one, hchoose_one,
      prodAdjChoose_eq_one_iff_of_pairwise_pos hp_tail hpos_tail]
    constructor
    · rintro ⟨rfl, hconst⟩ x hx y hy
      exact hconst x (by simpa using hx) y (by simpa using hy)
    · intro hall
      exact ⟨hall a (by simp) b (by simp), fun x hx y hy ↦
        hall x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩

/-- For `f < g` and `δ : (g - f).Partition`, there is a unique final type `ν : FinalType g`
realizing `(f, δ)` if and only if `δ` is a rectangular partition `Multiset.replicate e d` for some
`d, e > 0` with `d * e = g - f`. -/
theorem card_hasPartitionWith_eq_one_iff {g f : ℕ} (hf : f < g) (δ : (g - f).Partition) :
    #{ν : FinalType g | HasPartitionWith g f δ ν} = 1 ↔
      ∃ d e, 0 < d ∧ 0 < e ∧ d * e = g - f ∧ δ.parts = Multiset.replicate e d := by
  rw [card_hasPartitionWith hf.le δ,
    prodAdjChoose_eq_one_iff_of_pairwise_pos (sortedParts_pairwise δ)
      (fun x hx ↦ sortedParts_pos δ hx)]
  constructor
  · intro hall
    have hne : sortedParts δ ≠ [] := by
      intro hnil
      have := sortedParts_eq_nil_iff.mp hnil
      omega
    set d := (sortedParts δ).head hne
    set e := (sortedParts δ).length
    have hd_mem : d ∈ sortedParts δ := List.head_mem hne
    have hrep : sortedParts δ = List.replicate e d :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx ↦ hall x hx d hd_mem⟩
    have hparts : δ.parts = Multiset.replicate e d := by
      rw [← coe_sortedParts δ, hrep, Multiset.coe_replicate]
    have hde : d * e = g - f := by
      have hs := δ.parts_sum
      rw [hparts, Multiset.sum_replicate, smul_eq_mul, mul_comm] at hs
      exact hs
    exact ⟨d, e, sortedParts_pos δ hd_mem, List.length_pos_of_ne_nil hne, hde, hparts⟩
  · rintro ⟨d, e, _, _, _, hparts⟩ x hx y hy
    have hx' : x ∈ δ.parts := (Multiset.mem_sort _).mp hx
    have hy' : y ∈ δ.parts := (Multiset.mem_sort _).mp hy
    rw [hparts, Multiset.mem_replicate] at hx' hy'
    exact hx'.2.trans hy'.2.symm

/-- When `δ : (g - f).Partition` has `δ.parts = Multiset.replicate e d` with `d, e > 0` and
`f < g`, `uniqueFinalTypeOfReplicate g f d` is the unique final type realizing `(f, δ)`. -/
theorem eq_uniqueFinalTypeOfReplicate {g f d e : ℕ} (hf : f < g) {δ : (g - f).Partition}
    (hd : 0 < d) (he : 0 < e) (hparts : δ.parts = Multiset.replicate e d)
    {ν : FinalType g} (hν : HasPartitionWith g f δ ν) :
    ν = uniqueFinalTypeOfReplicate g f d := by
  have hde : d * e = g - f := by
    have hs := δ.parts_sum
    rw [hparts, Multiset.sum_replicate, smul_eq_mul, mul_comm] at hs
    exact hs
  have hcard1 : #{μ : FinalType g | HasPartitionWith g f δ μ} = 1 :=
    (card_hasPartitionWith_eq_one_iff hf δ).mpr ⟨d, e, hd, he, hde, hparts⟩
  obtain ⟨μ₀, hμ₀⟩ := Finset.card_eq_one.mp hcard1
  have hmem₁ : ν ∈ ({μ : FinalType g | HasPartitionWith g f δ μ} : Finset (FinalType g)) := by
    simpa using hν
  have hmem₂ :
      uniqueFinalTypeOfReplicate g f d ∈
        ({μ : FinalType g | HasPartitionWith g f δ μ} : Finset (FinalType g)) := by
    simpa using hasPartitionWith_uniqueFinalTypeOfReplicate hf.le hd hparts
  rw [hμ₀, Finset.mem_singleton] at hmem₁ hmem₂
  exact hmem₁.trans hmem₂.symm

end Counting

end Papers.arxiv_2601_17401
