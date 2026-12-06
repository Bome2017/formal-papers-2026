module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Constructing orientable and negative orientable sequences with asymptotically optimal
   period", arXiv:2603.18646, https://arxiv.org/abs/2603.18646. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2603_18646.CircuitPartition
public import Papers.arxiv_2603_18646.LempelLift

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Circuit Examples, Sharpness Witnesses, and Exact Value `\lambda(4, 3) = 30`

Concrete circuit partitions, reverse-complementary pairs, even-period negasymmetric circuit
counterexamples, composite-order strict-inequality witnesses for `s_k(n - 1)`, constructed negative
orientable and orientable sequence periods (Sections 2.2, 2.3, 3, and 4.3), and the exact extremal
period `maxOSPeriod 4 3 = 30` (Section 6) of `arXiv:2603.18646v2` under standard Lean axioms.

## Main declarations

- `example_n3_k3`, `example_n3_k5`, `example_n4_k3`, `sBound_three_four`,
  `remark_even_period_no_nega_tuple`, `example_n5_k3`, `example_n5_k3_sequences`, `example_n6_k3`,
  `example_n6_k3_sequences`, `example_n3_k4`, `example_n4_k4`, `example_n4_k4_sequences`,
  `example_revisit_pairs`, `example_negasymmetric_extension_n6_k3`.
- `maxOSPeriod_four_three`: exact extremal orientable sequence period `maxOSPeriod 4 3 = 30`.

## Source correspondence

Corresponds to `Adding_tuples_260814_w_bbl.tex` (`arXiv:2603.18646v2`): lines 442–552, 636–650,
694–709, 755–759, 1078–1081, 1222–1246, and 1518.

## Formalization Notes

See `README.md#formalization-notes` on `maxOSPeriod 4 3 = 30`.
-/

public section

namespace Papers.arxiv_2603_18646

open Finset Function

/-! ### Enlarged edge-set cardinality and decidable finite-enumeration bridges -/

section DecidableEnumeration

private lemma two_mul_ncard_of_isEnlargedEdgeSet_aux {k n : ℕ} (hk : 2 ≤ k)
    {X : Set (Fin n → ZMod k)} (hX : IsEnlargedEdgeSet k n X) :
    2 * X.ncard = 2 * (lowerPseudoweightEdges k n).ncard +
      {a ∈ middlePseudoweightEdges k n | ¬ IsNegasymmetricCircuit (Necklace.mk a)}.ncard := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨T, hT_sub, hT_pair, rfl⟩ := (isEnlargedEdgeSet_def k n X).mp hX
  set E₀ := lowerPseudoweightEdges k n
  set U : Set (Fin n → ZMod k) := ⋃ C ∈ T, circuitEdges C
  let f : (Fin n → ZMod k) → (Fin n → ZMod k) := fun a ↦ -tupleReverse a
  have hf_inv : Involutive f := fun a ↦ by
    dsimp only [f]; rw [tupleReverse_neg, neg_neg, tupleReverse_tupleReverse]
  set U' : Set (Fin n → ZMod k) := f '' U
  set M_nn : Set (Fin n → ZMod k) :=
    {a ∈ middlePseudoweightEdges k n | ¬ IsNegasymmetricCircuit (Necklace.mk a)}
  have hmem_U : ∀ a : Fin n → ZMod k, a ∈ U ↔ Necklace.mk a ∈ T := fun a ↦ by
    simp [U, mem_circuitEdges_iff]
  have hmem_U' : ∀ a : Fin n → ZMod k, a ∈ U' ↔ circuitNegReverse (Necklace.mk a) ∈ T := fun a ↦ by
    simp only [U', Set.mem_image, hmem_U, circuitNegReverse_mk]
    refine ⟨?_, fun haT ↦ ⟨f a, haT, hf_inv a⟩⟩
    rintro ⟨b, hbT, rfl⟩; change Necklace.mk (f (f b)) ∈ T; rwa [hf_inv b]
  have hU_sub : U ⊆ M_nn := fun a haU ↦ by
    obtain ⟨hC_mc, hC_nn⟩ := hT_sub _ ((hmem_U a).mp haU)
    obtain ⟨b, hb_mid, hba⟩ := mem_middleCircuits_iff.mp hC_mc
    exact ⟨(circuitEdges_subset_middlePseudoweightEdges hb_mid).1
      (mem_circuitEdges_iff.mpr hba.symm), hC_nn⟩
  have hdisj_UU' : Disjoint U U' := Set.disjoint_left.mpr fun a haU haU' ↦ by
    have haT := (hmem_U a).mp haU
    obtain ⟨hC_mc, hC_nn⟩ := hT_sub _ haT
    exact (hT_pair _ hC_mc hC_nn).mp haT ((hmem_U' a).mp haU')
  have hunion_UU' : U ∪ U' = M_nn := by
    ext a; simp only [Set.mem_union]
    refine ⟨?_, fun ⟨ha_mid, ha_nn⟩ ↦ ?_⟩
    · rintro (haU | ⟨b, hbU, rfl⟩)
      · exact hU_sub haU
      · obtain ⟨hb_mid, hb_nn⟩ := hU_sub hbU
        refine ⟨?_, by
          dsimp only [f]
          rwa [← circuitNegReverse_mk, isNegasymmetricCircuit_circuitNegReverse_iff]⟩
        rw [mem_middlePseudoweightEdges_iff] at hb_mid ⊢
        dsimp only [f]; rw [pseudoweight_neg hk, pseudoweight_tupleReverse, hb_mid]; ring
    · have hC_mc : Necklace.mk a ∈ middleCircuits k n :=
        mem_middleCircuits_iff.mpr ⟨a, ha_mid, rfl⟩
      by_cases haT : Necklace.mk a ∈ T
      · exact .inl ((hmem_U a).mpr haT)
      · exact .inr ((hmem_U' a).mpr (by
          by_contra hnot; exact haT ((hT_pair _ hC_mc ha_nn).mpr hnot)))
  have hdisj_E₀U : Disjoint E₀ U := Set.disjoint_left.mpr fun a ha0 haU ↦ by
    linarith [mem_lowerPseudoweightEdges_iff.mp ha0,
      mem_middlePseudoweightEdges_iff.mp (hU_sub haU).1]
  have hU'_card : U'.ncard = U.ncard := Set.ncard_image_of_injective U hf_inv.injective
  have hM_card : M_nn.ncard = U.ncard + U.ncard := by
    rw [← hunion_UU', Set.ncard_union_eq hdisj_UU' (Set.toFinite _) (Set.toFinite _), hU'_card]
  have hX_card : (E₀ ∪ U).ncard = E₀.ncard + U.ncard :=
    Set.ncard_union_eq hdisj_E₀U (Set.toFinite _) (Set.toFinite _)
  omega

private lemma ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : {x : α | P x}.ncard = (Finset.univ.filter P).card := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

private def twicePW {k n : ℕ} (a : Fin n → ZMod k) : ℕ :=
  ∑ i : Fin n, if a i = 0 then k else 2 * (a i).val

private lemma two_mul_pseudoweight_eq {k n : ℕ} (a : Fin n → ZMod k) :
    (2 : ℚ) * pseudoweight a = (twicePW a : ℚ) := by
  rw [pseudoweight_def, Finset.mul_sum, twicePW, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [symbolPseudoweight_def]; split_ifs <;> push_cast <;> ring

private lemma pseudoweight_eq_div_two_iff {k n m : ℕ} (a : Fin n → ZMod k) :
    pseudoweight a = (m : ℚ) / 2 ↔ twicePW a = m :=
  ⟨fun h ↦ by exact_mod_cast (show (twicePW a : ℚ) = m by linarith [two_mul_pseudoweight_eq a]),
    fun h ↦ by have hq : (twicePW a : ℚ) = m := by exact_mod_cast h
               linarith [two_mul_pseudoweight_eq a]⟩

private lemma pseudoweight_lt_div_two_iff {k n m : ℕ} (a : Fin n → ZMod k) :
    pseudoweight a < (m : ℚ) / 2 ↔ twicePW a < m :=
  ⟨fun h ↦ by exact_mod_cast (show (twicePW a : ℚ) < m by linarith [two_mul_pseudoweight_eq a]),
    fun h ↦ by have hq : (twicePW a : ℚ) < m := by exact_mod_cast h
               linarith [two_mul_pseudoweight_eq a]⟩

private lemma pseudoweightCount_div_two_eq {k n m : ℕ} [NeZero k] :
    pseudoweightCount k n ((m : ℚ) / 2) =
      (Finset.univ.filter (fun a : Fin n → ZMod k ↦ twicePW a = m)).card := by
  rw [pseudoweightCount_def]; simp_rw [pseudoweight_eq_div_two_iff]
  exact ncard_setOf_eq_card_filter _

private lemma pseudoweightCount_nat_eq {k n s : ℕ} [NeZero k] :
    pseudoweightCount k n (s : ℚ) =
      (Finset.univ.filter (fun a : Fin n → ZMod k ↦ twicePW a = 2 * s)).card := by
  rw [show (s : ℚ) = ((2 * s : ℕ) : ℚ) / 2 by push_cast; ring, pseudoweightCount_div_two_eq]

private lemma ncard_lowerPseudoweightEdges_eq {k n : ℕ} [NeZero k] :
    (lowerPseudoweightEdges k n).ncard =
      (Finset.univ.filter (fun a : Fin n → ZMod k ↦ twicePW a < k * n)).card := by
  have hset : lowerPseudoweightEdges k n = {a : Fin n → ZMod k | twicePW a < k * n} := by
    ext a
    rw [mem_lowerPseudoweightEdges_iff, show (k : ℚ) * n / 2 = ((k * n : ℕ) : ℚ) / 2 by
      push_cast; ring, pseudoweight_lt_div_two_iff]; rfl
  rw [hset]; exact ncard_setOf_eq_card_filter _

private def negRev {k n : ℕ} (a : Fin n → ZMod k) : Fin n → ZMod k := fun i ↦ -a i.rev

private lemma neg_tupleReverse_eq_negRev {k n : ℕ} (a : Fin n → ZMod k) :
    -tupleReverse a = negRev a := by ext i; simp [tupleReverse_apply, negRev]

private lemma isNegasymmetricTuple_iff_eq_negRev {k n : ℕ} {a : Fin n → ZMod k} :
    IsNegasymmetricTuple a ↔ a = negRev a := by
  rw [isNegasymmetricTuple_iff, neg_tupleReverse_eq_negRev]

private lemma isNegasymmetricCircuit_mk_iff_exists_wordRotate {k n : ℕ} [NeZero n]
    (a : Fin n → ZMod k) :
    IsNegasymmetricCircuit (Necklace.mk a) ↔ ∃ r : Fin n, wordRotate n r.1 a = negRev a := by
  rw [isNegasymmetricCircuit_iff_circuitNegReverse_eq, circuitNegReverse_mk,
    neg_tupleReverse_eq_negRev, eq_comm, Necklace.mk_eq_mk_iff, ← necklaceSetoid_rel_iff,
    necklaceSetoid_rel_iff_exists_fin]

private def valList {k n : ℕ} (a : Fin n → ZMod k) : List ℕ := List.ofFn fun i ↦ (a i).val

private lemma valList_injective {k n : ℕ} [NeZero k] :
    Injective (valList (k := k) (n := n)) :=
  fun _ _ h ↦ funext fun i ↦ ZMod.val_injective k (congrFun (List.ofFn_injective h) i)

private abbrev isCanonRep {k n : ℕ} (a : Fin n → ZMod k) : Prop :=
  ∀ r : Fin n, valList a ≤ valList (wordRotate n r.1 a)

private lemma existsUnique_canonRep {k n : ℕ} [NeZero k] [NeZero n] (C : Necklace (ZMod k) n) :
    ∃! a : Fin n → ZMod k, Necklace.mk a = C ∧ isCanonRep a := by
  obtain ⟨a₀, rfl⟩ := necklace_exists_rep C
  let img : Finset (List ℕ) := Finset.univ.image fun r : Fin n ↦ valList (wordRotate n r.1 a₀)
  have hne : img.Nonempty := ⟨valList (wordRotate n (0 : Fin n).1 a₀),
    Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin n))⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp (Finset.min'_mem img hne)
  let a := wordRotate n r₀.1 a₀
  have ha_can : isCanonRep a := fun r ↦ by
    have hmem : valList (wordRotate n r.1 a) ∈ img := by
      dsimp only [a]; rw [← wordRotate_add, ← wordRotate_mod]
      exact Finset.mem_image_of_mem _
        (Finset.mem_univ (⟨(r.1 + r₀.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n))
    dsimp only [a]; rw [hr₀]; exact Finset.min'_le img _ hmem
  refine ⟨a, ⟨Necklace.mk_wordRotate n r₀.1 a₀, ha_can⟩, fun b ⟨hb_eq, hb_can⟩ ↦ ?_⟩
  have hab : Necklace.mk a = Necklace.mk b := (Necklace.mk_wordRotate n r₀.1 a₀).trans hb_eq.symm
  obtain ⟨r₁, hr₁⟩ :=
    necklaceSetoid_rel_iff_exists_fin.mp (necklaceSetoid_rel_iff.mpr (Necklace.mk_eq_mk_iff.mp hab))
  obtain ⟨r₂, hr₂⟩ := necklaceSetoid_rel_iff_exists_fin.mp
    (necklaceSetoid_rel_iff.mpr (Necklace.mk_eq_mk_iff.mp hab.symm))
  exact valList_injective (le_antisymm (hr₂ ▸ hb_can r₂) (hr₁ ▸ ha_can r₁))

private lemma ncard_necklace_eq_card_canon {k n : ℕ} [NeZero k] [NeZero n]
    (Q : Necklace (ZMod k) n → Prop) (q : (Fin n → ZMod k) → Prop) [DecidablePred q]
    (hq : ∀ a : Fin n → ZMod k, q a ↔ Q (Necklace.mk a)) :
    {C : Necklace (ZMod k) n | Q C}.ncard =
      (Finset.univ.filter (fun a : Fin n → ZMod k ↦ q a ∧ isCanonRep a)).card := by
  have himg : {C : Necklace (ZMod k) n | Q C} =
      Necklace.mk '' {a : Fin n → ZMod k | q a ∧ isCanonRep a} := by
    ext C; simp only [Set.mem_image]
    constructor
    · intro hC
      obtain ⟨a, ⟨rfl, hc⟩, _⟩ := existsUnique_canonRep C
      exact ⟨a, ⟨(hq a).mpr hC, hc⟩, rfl⟩
    · rintro ⟨a, ⟨ha, _⟩, rfl⟩
      exact (hq a).mp ha
  have hinj : Set.InjOn Necklace.mk {a : Fin n → ZMod k | q a ∧ isCanonRep a} :=
    fun a₁ ha₁ a₂ ha₂ heq ↦
      let ⟨_, _, hu⟩ := existsUnique_canonRep (Necklace.mk a₂)
      (hu a₁ ⟨heq, ha₁.2⟩).trans (hu a₂ ⟨rfl, ha₂.2⟩).symm
  rw [himg, hinj.ncard_image, ncard_setOf_eq_card_filter]

private def orbitFinset {k n : ℕ} (a : Fin n → ZMod k) : Finset (Fin n → ZMod k) :=
  Finset.univ.image fun r : Fin n ↦ wordRotate n r.1 a

private lemma circuitEdges_mk_eq_coe_orbitFinset {k n : ℕ} [NeZero n] (a : Fin n → ZMod k) :
    circuitEdges (Necklace.mk a) = (orbitFinset a : Set (Fin n → ZMod k)) := by
  ext b
  simp only [orbitFinset, mem_circuitEdges_iff, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.mem_range]
  rw [eq_comm, Necklace.mk_eq_mk_iff, ← necklaceSetoid_rel_iff, necklaceSetoid_rel_iff_exists_fin]

private lemma circuitPeriod_mk_eq_card {k n : ℕ} [NeZero n] (a : Fin n → ZMod k) :
    circuitPeriod (Necklace.mk a) = (orbitFinset a).card := by
  rw [← ncard_circuitEdges, circuitEdges_mk_eq_coe_orbitFinset, Set.ncard_coe_finset]

private lemma ncard_negaTuples_mk_eq_card {k n : ℕ} [NeZero n] (a : Fin n → ZMod k) :
    {b ∈ circuitEdges (Necklace.mk a) | IsNegasymmetricTuple b}.ncard =
      ((orbitFinset a).filter (fun b ↦ b = negRev b)).card := by
  have hset : {b ∈ circuitEdges (Necklace.mk a) | IsNegasymmetricTuple b} =
      (((orbitFinset a).filter (fun b ↦ b = negRev b) : Finset (Fin n → ZMod k)) :
        Set (Fin n → ZMod k)) := by
    ext b
    rw [Finset.mem_coe, Finset.mem_filter, ← Finset.mem_coe, ← circuitEdges_mk_eq_coe_orbitFinset,
      ← isNegasymmetricTuple_iff_eq_negRev]; rfl
  rw [hset, Set.ncard_coe_finset]

private lemma mem_middleCircuits_mk_iff_twicePW {k n : ℕ} (a : Fin n → ZMod k) :
    Necklace.mk a ∈ middleCircuits k n ↔ twicePW a = k * n := by
  have hmid : ∀ b : Fin n → ZMod k, b ∈ middlePseudoweightEdges k n ↔ twicePW b = k * n := fun b ↦
    by rw [mem_middlePseudoweightEdges_iff,
         show (k : ℚ) * n / 2 = ((k * n : ℕ) : ℚ) / 2 by push_cast; ring,
         pseudoweight_eq_div_two_iff]
  rw [mem_middleCircuits_iff]
  exact ⟨fun ⟨b, hb, hba⟩ ↦ (hmid a).mp
      ((circuitEdges_subset_middlePseudoweightEdges hb).1 (mem_circuitEdges_iff.mpr hba.symm)),
    fun ha ↦ ⟨a, (hmid a).mpr ha, rfl⟩⟩

private lemma ncard_middleCircuits_eq {k n : ℕ} [NeZero k] [NeZero n] :
    (middleCircuits k n).ncard =
      (Finset.univ.filter (fun a : Fin n → ZMod k ↦ twicePW a = k * n ∧ isCanonRep a)).card :=
  ncard_necklace_eq_card_canon (· ∈ middleCircuits k n) (fun a ↦ twicePW a = k * n)
    fun a ↦ (mem_middleCircuits_mk_iff_twicePW a).symm

private lemma ncard_negaCircuitSet_eq {i n k : ℕ} [NeZero k] [NeZero n] :
    (negaCircuitSet i n k).ncard =
      (Finset.univ.filter (fun a : Fin n → ZMod k ↦
        (twicePW a = k * n ∧ (∃ r : Fin n, wordRotate n r.1 a = negRev a) ∧
          ((orbitFinset a).filter (fun b ↦ b = negRev b)).card = i) ∧ isCanonRep a)).card := by
  refine ncard_necklace_eq_card_canon (· ∈ negaCircuitSet i n k) _ fun a ↦ ?_
  rw [mem_negaCircuitSet_iff, mem_middleCircuits_mk_iff_twicePW,
    isNegasymmetricCircuit_mk_iff_exists_wordRotate, ncard_negaTuples_mk_eq_card]

private lemma ncard_enlargedEdgeSet_eq {k n : ℕ} [NeZero k] [NeZero n] (hk : 2 ≤ k) :
    (enlargedEdgeSet k n).ncard =
      (2 * (Finset.univ.filter (fun a : Fin n → ZMod k ↦ twicePW a < k * n)).card +
        (Finset.univ.filter (fun a : Fin n → ZMod k ↦
          twicePW a = k * n ∧ ¬ ∃ r : Fin n, wordRotate n r.1 a = negRev a)).card) / 2 := by
  have h2 := two_mul_ncard_of_isEnlargedEdgeSet_aux hk
    (isEnlargedEdgeSet_enlargedEdgeSet (by omega : 1 ≤ k) (n := n))
  rw [ncard_lowerPseudoweightEdges_eq] at h2
  have hmid_nn : {a ∈ middlePseudoweightEdges k n | ¬ IsNegasymmetricCircuit (Necklace.mk a)} =
      {a : Fin n → ZMod k |
        twicePW a = k * n ∧ ¬ ∃ r : Fin n, wordRotate n r.1 a = negRev a} := by
    ext a
    simp only [mem_middlePseudoweightEdges_iff,
      show (k : ℚ) * n / 2 = ((k * n : ℕ) : ℚ) / 2 by push_cast; ring,
      pseudoweight_eq_div_two_iff, isNegasymmetricCircuit_mk_iff_exists_wordRotate]
  rw [hmid_nn, ncard_setOf_eq_card_filter
    (fun a : Fin n → ZMod k ↦
      twicePW a = k * n ∧ ¬ ∃ r : Fin n, wordRotate n r.1 a = negRev a)] at h2
  omega

/-- Curried `m₁ + m₂` tuple concatenation keeping kernel `decide` list depth shallow. -/
private def joinFin {α : Type*} {m₁ m₂ : ℕ} (u : Fin m₁ → α) (v : Fin m₂ → α) :
    Fin (m₁ + m₂) → α :=
  fun i ↦ if hi : i.1 < m₁ then u ⟨i.1, hi⟩ else v ⟨i.1 - m₁, by omega⟩

private def splitFinEquiv {α : Type*} (m₁ m₂ : ℕ) :
    ((Fin m₁ → α) × (Fin m₂ → α)) ≃ (Fin (m₁ + m₂) → α) where
  toFun p := joinFin p.1 p.2
  invFun a := (fun i ↦ a ⟨i.1, by omega⟩, fun i ↦ a ⟨m₁ + i.1, by omega⟩)
  left_inv := fun ⟨u, v⟩ ↦ Prod.ext (funext fun i ↦ by simp [joinFin, i.2])
    (funext fun i ↦ by
      have hnot : ¬ m₁ + i.1 < m₁ := by omega
      simp [joinFin, hnot])
  right_inv a := funext fun i ↦ by
    dsimp only [joinFin]; split_ifs with hi
    · rfl
    · exact congrArg a (Fin.ext (by dsimp; omega))

private lemma card_filter_fin6_eq_sum (P : (Fin 6 → ZMod 3) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ u : Fin 3 → ZMod 3,
        (Finset.univ.filter (fun v : Fin 3 → ZMod 3 ↦ P (joinFin u v))).card := by
  rw [Finset.card_filter, ← Equiv.sum_comp (splitFinEquiv 3 3), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ ↦ (Finset.card_filter _ _).symm

private lemma lowerPseudoweightEdges_subset_enlargedEdgeSet {k n : ℕ} (hk : 1 ≤ k) :
    lowerPseudoweightEdges k n ⊆ enlargedEdgeSet k n := by
  obtain ⟨_, _, _, heq⟩ := (isEnlargedEdgeSet_def k n _).mp (isEnlargedEdgeSet_enlargedEdgeSet hk)
  exact heq ▸ Set.subset_union_left

private lemma exists_nos_and_os_of_ncard_enlargedEdgeSet {k n m m3 : ℕ} [NeZero k]
    (hk : 3 ≤ k) (hn : 3 ≤ n) (hcard : (enlargedEdgeSet k n).ncard = m) (hmul : k * m = m3) :
    (∃ S : ℕ → ZMod k,
        IsNegativeOrientableSequence k n S ∧ Dynamics.seqMinimalPeriod S = m) ∧
      (∃ S' : ℕ → ZMod k,
        IsOrientableSequence k (n + 1) S' ∧ Dynamics.seqMinimalPeriod S' = m3) := by
  have heul : IsEulerianDigraph (subdigraphOfEdges (enlargedEdgeSet k n)) :=
    enlargedDigraph_def k n ▸ isEulerianDigraph_enlargedDigraph hk hn
  have hanti := isAntinegasymmetricSet_enlargedEdgeSet (n := n) (by omega : 2 ≤ k)
  obtain ⟨⟨S, hNOS, hperS⟩, _⟩ := exists_nos_of_isEulerianDigraph (by omega : 2 ≤ k)
    (by omega : 2 ≤ n) (nonempty_enlargedEdgeSet hk (by omega : 1 ≤ n)) heul hanti
  obtain ⟨⟨S', hOS, hperS'⟩, _⟩ := exists_os_lempelPreimage_of_superset_lower hn hk
    (lowerPseudoweightEdges_subset_enlargedEdgeSet (by omega : 1 ≤ k)) hanti heul
  exact ⟨⟨S, hNOS, hperS.trans hcard⟩, ⟨S', hOS, hperS'.trans (by rw [hcard, hmul])⟩⟩

end DecidableEnumeration

/-! ### Section 2.2, Section 2.3, Section 3, and Section 4.3 Concrete Examples -/

section ConcreteExamples

/-- Concrete evaluation for `n = 3, k = 3` (Example 2.1 and Table 2,
`Adding_tuples_260814_w_bbl.tex:442–449, 1228`):
`r_{3, 3, 9 / 2} = 7`, `\mathcal{C}_3(2)` consists of `3` negasymmetric circuits (all in
`N_1(3, 3)`), and `|X_3(2)| = s_3(2) = 10`. -/
theorem example_n3_k3 :
    pseudoweightCount 3 3 (9 / 2) = 7 ∧ (middleCircuits 3 3).ncard = 3 ∧
      (negaCircuitSet 0 3 3).ncard = 0 ∧ (negaCircuitSet 1 3 3).ncard = 3 ∧
      (negaCircuitSet 2 3 3).ncard = 0 ∧ (enlargedEdgeSet 3 3).ncard = 10 ∧
      sBound 3 3 = 10 := by
  have h0 : (negaCircuitSet 0 3 3).ncard = 0 := by rw [ncard_negaCircuitSet_eq]; decide
  have h1 : (negaCircuitSet 1 3 3).ncard = 3 := by rw [ncard_negaCircuitSet_eq]; decide
  have h2 : (negaCircuitSet 2 3 3).ncard = 0 := by rw [ncard_negaCircuitSet_eq]; decide
  refine ⟨by simpa using (show pseudoweightCount 3 3 ((9 : ℕ) / 2) = 7 by
      rw [pseudoweightCount_div_two_eq]; decide),
    by rw [ncard_middleCircuits_eq]; decide, h0, h1, h2,
    by rw [ncard_enlargedEdgeSet_eq (by decide)]; decide, ?_⟩
  rw [sBound_def, h0, h1, h2,
    oddPart_eq_of_pow_two_mul_odd (n := 3) (t := 0) (m := 3) (by decide) (by decide),
    parityFactor_of_odd (by decide)]
  norm_num

/-- Concrete evaluation for `n = 3, k = 5`:
`r_{5, 3, 15 / 2} = 13` and all `5` circuits in `\mathcal{C}_5(2)` belong to `N_1(3, 5)`. -/
theorem example_n3_k5 :
    pseudoweightCount 5 3 (15 / 2) = 13 ∧ (middleCircuits 5 3).ncard = 5 ∧
      (negaCircuitSet 1 3 5).ncard = 5 :=
  ⟨by simpa using (show pseudoweightCount 5 3 ((15 : ℕ) / 2) = 13 by
        rw [pseudoweightCount_div_two_eq]; decide),
    by rw [ncard_middleCircuits_eq]; decide, by rw [ncard_negaCircuitSet_eq]; decide⟩

/-- Concrete evaluation for `n = 4, k = 3`: `r_{3, 4, 6} = 19`,
`|\mathcal{C}_3(3)| = 6` with `N_0 = 1, N_1 = 1, N_2 = 4`, and `|E_3(3)| = |X_3(3)| = 31`. -/
theorem example_n4_k3 :
    pseudoweightCount 3 4 6 = 19 ∧ (middleCircuits 3 4).ncard = 6 ∧
      (negaCircuitSet 0 4 3).ncard = 1 ∧ (negaCircuitSet 1 4 3).ncard = 1 ∧
      (negaCircuitSet 2 4 3).ncard = 4 ∧ (lowerPseudoweightEdges 3 4).ncard = 31 ∧
      (enlargedEdgeSet 3 4).ncard = 31 :=
  ⟨by simpa using (show pseudoweightCount 3 4 (6 : ℕ) = 19 by
        rw [pseudoweightCount_nat_eq]; decide),
    by rw [ncard_middleCircuits_eq]; decide, by rw [ncard_negaCircuitSet_eq]; decide,
    by rw [ncard_negaCircuitSet_eq]; decide, by rw [ncard_negaCircuitSet_eq]; decide,
    by rw [ncard_lowerPseudoweightEdges_eq]; decide,
    by rw [ncard_enlargedEdgeSet_eq (by decide)]; decide⟩

/-- Lower-bound comparison for `n = 4, k = 3`: `s_3(3) = 30 < 31 =
|X_3(3)|`. -/
theorem sBound_three_four :
    sBound 3 4 = 30 ∧ sBound 3 4 < ((enlargedEdgeSet 3 4).ncard : ℤ) := by
  have hs : sBound 3 4 = 30 := by
    rw [sBound_def, example_n4_k3.2.2.1, example_n4_k3.2.2.2.1, example_n4_k3.2.2.2.2.1,
      oddPart_eq_of_pow_two_mul_odd (n := 4) (t := 2) (m := 1) (by decide) (by decide),
      parityFactor_of_odd (by decide)]
    norm_num
  exact ⟨hs, by rw [hs, example_n4_k3.2.2.2.2.2.2]; norm_num⟩

/-- Even-period counterexample (Remark 2.4, `Adding_tuples_260814_w_bbl.tex:694–709`): for
`n = 4, k = 3`, the circuit `[1, 0, 2, 0]` belongs to `\mathcal{C}_3(3)`, has even minimal period
`4`, and is negasymmetric, yet contains zero negasymmetric `4`-tuples. -/
theorem remark_even_period_no_nega_tuple :
    let C := Necklace.mk (![1, 0, 2, 0] : Fin 4 → ZMod 3)
    C ∈ middleCircuits 3 4 ∧ circuitPeriod C = 4 ∧ IsNegasymmetricCircuit C ∧
      (∀ a ∈ circuitEdges C, ¬ IsNegasymmetricTuple a) ∧ C ∈ negaCircuitSet 0 4 3 := by
  dsimp only
  have hmc : Necklace.mk (![1, 0, 2, 0] : Fin 4 → ZMod 3) ∈ middleCircuits 3 4 := by
    rw [mem_middleCircuits_mk_iff_twicePW]; decide
  have hper : circuitPeriod (Necklace.mk (![1, 0, 2, 0] : Fin 4 → ZMod 3)) = 4 := by
    rw [circuitPeriod_mk_eq_card]; decide
  have hneg : IsNegasymmetricCircuit (Necklace.mk (![1, 0, 2, 0] : Fin 4 → ZMod 3)) := by
    rw [isNegasymmetricCircuit_mk_iff_exists_wordRotate]; decide
  have hzero :
      {a ∈ circuitEdges (Necklace.mk (![1, 0, 2, 0] : Fin 4 → ZMod 3)) |
        IsNegasymmetricTuple a}.ncard = 0 := by
    rw [ncard_negaTuples_mk_eq_card]; decide
  refine ⟨hmc, hper, hneg, fun a haC ha_nega ↦ ?_, mem_negaCircuitSet_iff.mpr ⟨hmc, hneg, hzero⟩⟩
  exact Set.eq_empty_iff_forall_notMem.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp hzero) a
    ⟨haC, ha_nega⟩

/-- Concrete evaluation for `n = 5, k = 3`: `r_{3, 5, 15 / 2} = 51`,
`|\mathcal{C}_3(4)| = 11`, `|N_1(5, 3)| = 9`, `|E_3(4)| = 96`, and `|X_3(4)| = s_3(4) = 101`. -/
theorem example_n5_k3 :
    pseudoweightCount 3 5 (15 / 2) = 51 ∧ (middleCircuits 3 5).ncard = 11 ∧
      (negaCircuitSet 1 5 3).ncard = 9 ∧ (lowerPseudoweightEdges 3 5).ncard = 96 ∧
      (enlargedEdgeSet 3 5).ncard = 101 ∧ sBound 3 5 = 101 := by
  have h0 : (negaCircuitSet 0 5 3).ncard = 0 := by rw [ncard_negaCircuitSet_eq]; decide
  have h1 : (negaCircuitSet 1 5 3).ncard = 9 := by rw [ncard_negaCircuitSet_eq]; decide
  have h2 : (negaCircuitSet 2 5 3).ncard = 0 := by rw [ncard_negaCircuitSet_eq]; decide
  refine ⟨by simpa using (show pseudoweightCount 3 5 ((15 : ℕ) / 2) = 51 by
      rw [pseudoweightCount_div_two_eq]; decide),
    by rw [ncard_middleCircuits_eq]; decide, h1,
    by rw [ncard_lowerPseudoweightEdges_eq]; decide,
    by rw [ncard_enlargedEdgeSet_eq (by decide)]; decide, ?_⟩
  rw [sBound_def, h0, h1, h2,
    oddPart_eq_of_pow_two_mul_odd (n := 5) (t := 0) (m := 5) (by decide) (by decide),
    parityFactor_of_odd (by decide)]
  norm_num

/-- Constructed sequences for `n = 5, k = 3` (Example 2.4,
`Adding_tuples_260814_w_bbl.tex:471–487`): existence of a `\mathcal{NOS}_3(5)` of minimal period
`101` and an `\mathcal{OS}_3(6)` of minimal period `303`. -/
theorem example_n5_k3_sequences :
    (∃ S : ℕ → ZMod 3, IsNegativeOrientableSequence 3 5 S ∧ Dynamics.seqMinimalPeriod S = 101) ∧
      (∃ S' : ℕ → ZMod 3, IsOrientableSequence 3 6 S' ∧ Dynamics.seqMinimalPeriod S' = 303) :=
  exists_nos_and_os_of_ncard_enlargedEdgeSet (by decide) (by decide)
    example_n5_k3.2.2.2.2.1 rfl

/-- Concrete circuit partition counts for `n = 6, k = 3`:
`r_{3, 6, 9} = 141`, `|\mathcal{C}_3(5)| = 26` with `N_0 = 3, N_1 = 3, N_2 = 12`, and
`|E_3(5)| = 294`. -/
theorem example_n6_k3 :
    pseudoweightCount 3 6 9 = 141 ∧ (middleCircuits 3 6).ncard = 26 ∧
      (negaCircuitSet 0 6 3).ncard = 3 ∧ (negaCircuitSet 1 6 3).ncard = 3 ∧
      (negaCircuitSet 2 6 3).ncard = 12 ∧ (lowerPseudoweightEdges 3 6).ncard = 294 :=
  ⟨by simpa using (show pseudoweightCount 3 6 (9 : ℕ) = 141 by
        rw [pseudoweightCount_nat_eq, card_filter_fin6_eq_sum]; decide),
    by rw [ncard_middleCircuits_eq, card_filter_fin6_eq_sum]; decide,
    by rw [ncard_negaCircuitSet_eq, card_filter_fin6_eq_sum]; decide,
    by rw [ncard_negaCircuitSet_eq, card_filter_fin6_eq_sum]; decide,
    by rw [ncard_negaCircuitSet_eq, card_filter_fin6_eq_sum]; decide,
    by rw [ncard_lowerPseudoweightEdges_eq, card_filter_fin6_eq_sum]; decide⟩

/-- Enlarged set size, strict composite-order gap `s_3(5) = 316 < 318 = |X_3(5)|`, and constructed
`\mathcal{NOS}_3(6)` (period `318`) and `\mathcal{OS}_3(7)` (period `954`) sequences
(Examples 2.5 and 3.1, `Adding_tuples_260814_w_bbl.tex:489–519, 755–759`). -/
theorem example_n6_k3_sequences :
    (enlargedEdgeSet 3 6).ncard = 318 ∧ sBound 3 6 = 316 ∧
      sBound 3 6 < ((enlargedEdgeSet 3 6).ncard : ℤ) ∧
      (∃ S : ℕ → ZMod 3, IsNegativeOrientableSequence 3 6 S ∧ Dynamics.seqMinimalPeriod S = 318) ∧
      (∃ S' : ℕ → ZMod 3, IsOrientableSequence 3 7 S' ∧ Dynamics.seqMinimalPeriod S' = 954) := by
  have hX : (enlargedEdgeSet 3 6).ncard = 318 := by
    rw [ncard_enlargedEdgeSet_eq (by decide), card_filter_fin6_eq_sum, card_filter_fin6_eq_sum]
    decide
  have hs : sBound 3 6 = 316 := by
    rw [sBound_def, example_n6_k3.2.2.1, example_n6_k3.2.2.2.1, example_n6_k3.2.2.2.2.1,
      oddPart_eq_of_pow_two_mul_odd (n := 6) (t := 1) (m := 3) (by decide) (by decide),
      parityFactor_of_odd (by decide)]
    norm_num
  obtain ⟨hNOS, hOS⟩ := exists_nos_and_os_of_ncard_enlargedEdgeSet (by decide) (by decide) hX rfl
  exact ⟨hX, hs, by rw [hs, hX]; norm_num, hNOS, hOS⟩

/-- Concrete evaluation for `n = 3, k = 4`:
`r_{4, 3, 6} = 20` and all `8` circuits in `\mathcal{C}_4(2)` belong to `N_1(3, 4)`. -/
theorem example_n3_k4 :
    pseudoweightCount 4 3 6 = 20 ∧ (middleCircuits 4 3).ncard = 8 ∧
      (negaCircuitSet 1 3 4).ncard = 8 :=
  ⟨by simpa using (show pseudoweightCount 4 3 (6 : ℕ) = 20 by
        rw [pseudoweightCount_nat_eq]; decide),
    by rw [ncard_middleCircuits_eq]; decide, by rw [ncard_negaCircuitSet_eq]; decide⟩

/-- Concrete circuit partition counts for `n = 4, k = 4`:
`r_{4, 4, 8} = 70`, `|\mathcal{C}_4(3)| = 20` with `N_0 = 7, N_1 = 2, N_2 = 7`, and
`|E_4(3)| = 93`. -/
theorem example_n4_k4 :
    pseudoweightCount 4 4 8 = 70 ∧ (middleCircuits 4 4).ncard = 20 ∧
      (negaCircuitSet 0 4 4).ncard = 7 ∧ (negaCircuitSet 1 4 4).ncard = 2 ∧
      (negaCircuitSet 2 4 4).ncard = 7 ∧ (lowerPseudoweightEdges 4 4).ncard = 93 :=
  ⟨by simpa using (show pseudoweightCount 4 4 (8 : ℕ) = 70 by
        rw [pseudoweightCount_nat_eq]; decide),
    by rw [ncard_middleCircuits_eq]; decide, by rw [ncard_negaCircuitSet_eq]; decide,
    by rw [ncard_negaCircuitSet_eq]; decide, by rw [ncard_negaCircuitSet_eq]; decide,
    by rw [ncard_lowerPseudoweightEdges_eq]; decide⟩

/-- Enlarged set size, strict composite-order gap `s_4(3) = 99 < 101 = |X_4(3)|`, and constructed
`\mathcal{NOS}_4(4)` (period `101`) and `\mathcal{OS}_4(5)` (period `404`) sequences
(Example 2.7, `Adding_tuples_260814_w_bbl.tex:528–552`). -/
theorem example_n4_k4_sequences :
    (enlargedEdgeSet 4 4).ncard = 101 ∧ sBound 4 4 = 99 ∧
      sBound 4 4 < ((enlargedEdgeSet 4 4).ncard : ℤ) ∧
      (∃ S : ℕ → ZMod 4, IsNegativeOrientableSequence 4 4 S ∧ Dynamics.seqMinimalPeriod S = 101) ∧
      (∃ S' : ℕ → ZMod 4, IsOrientableSequence 4 5 S' ∧ Dynamics.seqMinimalPeriod S' = 404) := by
  have hX : (enlargedEdgeSet 4 4).ncard = 101 := by
    rw [ncard_enlargedEdgeSet_eq (by decide)]; decide
  have hs : sBound 4 4 = 99 := by
    rw [sBound_def, example_n4_k4.2.2.1, example_n4_k4.2.2.2.1, example_n4_k4.2.2.2.2.1,
      oddPart_eq_of_pow_two_mul_odd (n := 4) (t := 2) (m := 1) (by decide) (by decide),
      parityFactor_of_even (by decide)]
    norm_num
  obtain ⟨hNOS, hOS⟩ := exists_nos_and_os_of_ncard_enlargedEdgeSet (by decide) (by decide) hX rfl
  exact ⟨hX, hs, by rw [hs, hX]; norm_num, hNOS, hOS⟩

private lemma isRevCompPair_mk {k n : ℕ} [NeZero n] {a b : Fin n → ZMod k}
    (ha : twicePW a = k * n) (hnn : ¬ ∃ r : Fin n, wordRotate n r.1 a = negRev a)
    (hrev : ∃ r : Fin n, wordRotate n r.1 (negRev a) = b) :
    Necklace.mk a ∈ middleCircuits k n ∧ ¬ IsNegasymmetricCircuit (Necklace.mk a) ∧
      circuitNegReverse (Necklace.mk a) = Necklace.mk b :=
  ⟨(mem_middleCircuits_mk_iff_twicePW a).mpr ha,
    (isNegasymmetricCircuit_mk_iff_exists_wordRotate a).not.mpr hnn, by
      rw [circuitNegReverse_mk, neg_tupleReverse_eq_negRev, Necklace.mk_eq_mk_iff,
        ← necklaceSetoid_rel_iff, necklaceSetoid_rel_iff_exists_fin]
      exact hrev⟩

/-- Reverse-complementary pairs of non-negasymmetric circuits (Example 2.8,
`Adding_tuples_260814_w_bbl.tex:636–650`): `([01221], [02112])` for `(n, k) = (5, 3)`, the four
pairs for `(n, k) = (6, 3)`, and the two pairs for `(n, k) = (4, 4)`. -/
theorem example_revisit_pairs :
    let c5a := Necklace.mk (![0, 1, 2, 2, 1] : Fin 5 → ZMod 3)
    let c5b := Necklace.mk (![0, 2, 1, 1, 2] : Fin 5 → ZMod 3)
    (c5a ∈ middleCircuits 3 5 ∧ ¬ IsNegasymmetricCircuit c5a ∧ circuitNegReverse c5a = c5b) ∧
      circuitNegReverse (Necklace.mk (![0, 0, 1, 2, 2, 1] : Fin 6 → ZMod 3)) =
        Necklace.mk (![0, 0, 2, 1, 1, 2] : Fin 6 → ZMod 3) ∧
      circuitNegReverse (Necklace.mk (![0, 1, 0, 1, 2, 2] : Fin 6 → ZMod 3)) =
        Necklace.mk (![0, 2, 0, 1, 1, 2] : Fin 6 → ZMod 3) ∧
      circuitNegReverse (Necklace.mk (![0, 1, 0, 2, 1, 2] : Fin 6 → ZMod 3)) =
        Necklace.mk (![0, 2, 0, 1, 2, 1] : Fin 6 → ZMod 3) ∧
      circuitNegReverse (Necklace.mk (![0, 1, 0, 2, 2, 1] : Fin 6 → ZMod 3)) =
        Necklace.mk (![0, 2, 0, 2, 1, 1] : Fin 6 → ZMod 3) ∧
      circuitNegReverse (Necklace.mk (![0, 1, 3, 2] : Fin 4 → ZMod 4)) =
        Necklace.mk (![0, 2, 1, 3] : Fin 4 → ZMod 4) ∧
      circuitNegReverse (Necklace.mk (![0, 2, 3, 1] : Fin 4 → ZMod 4)) =
        Necklace.mk (![0, 3, 1, 2] : Fin 4 → ZMod 4) :=
  ⟨isRevCompPair_mk (by decide) (by decide) (by decide),
    (isRevCompPair_mk (by decide) (by decide) (by decide)).2.2,
    (isRevCompPair_mk (by decide) (by decide) (by decide)).2.2,
    (isRevCompPair_mk (by decide) (by decide) (by decide)).2.2,
    (isRevCompPair_mk (by decide) (by decide) (by decide)).2.2,
    (isRevCompPair_mk (by decide) (by decide) (by decide)).2.2,
    (isRevCompPair_mk (by decide) (by decide) (by decide)).2.2⟩

/-- Concrete negasymmetric extension witness (Example 4.1,
`Adding_tuples_260814_w_bbl.tex:1078–1081`): for `k = 3`, `(1, 2, 0, 1, 2)` is a negasymmetric
`5`-tuple, and `[1, 2, 0, 1, 2, 0]` is a negasymmetric circuit in `\mathcal{C}_3(5)` of minimal
period `3` whose unique negasymmetric `6`-tuple is `(2, 0, 1, 2, 0, 1)`. -/
theorem example_negasymmetric_extension_n6_k3 :
    let C := Necklace.mk (![1, 2, 0, 1, 2, 0] : Fin 6 → ZMod 3)
    IsNegasymmetricTuple (![1, 2, 0, 1, 2] : Fin 5 → ZMod 3) ∧ C ∈ middleCircuits 3 6 ∧
      IsNegasymmetricCircuit C ∧ circuitPeriod C = 3 ∧
      {a ∈ circuitEdges C | IsNegasymmetricTuple a} = {![2, 0, 1, 2, 0, 1]} := by
  dsimp only
  refine ⟨by rw [isNegasymmetricTuple_iff_eq_negRev]; decide,
    by rw [mem_middleCircuits_mk_iff_twicePW]; decide,
    by rw [isNegasymmetricCircuit_mk_iff_exists_wordRotate]; decide,
    by rw [circuitPeriod_mk_eq_card]; decide, ?_⟩
  ext b
  change (b ∈ circuitEdges (Necklace.mk (![1, 2, 0, 1, 2, 0] : Fin 6 → ZMod 3)) ∧
    IsNegasymmetricTuple b) ↔ b = ![2, 0, 1, 2, 0, 1]
  rw [circuitEdges_mk_eq_coe_orbitFinset, Finset.mem_coe, isNegasymmetricTuple_iff_eq_negRev]
  refine ⟨?_, fun h ↦ by subst h; decide⟩
  rintro ⟨hb_orb, hb_neg⟩
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hb_orb
  revert hb_neg; fin_cases r <;> decide

end ConcreteExamples

/-! ### Exact Extremal Orientable Sequence Period `maxOSPeriod 4 3 = 30` -/

section MaxOSPeriodFourThree

private def prefix3 (e : Fin 4 → ZMod 3) : Fin 3 → ZMod 3 := fun j ↦ e ⟨j.1, by omega⟩
private def suffix3 (e : Fin 4 → ZMod 3) : Fin 3 → ZMod 3 := fun j ↦ e ⟨j.1 + 1, by omega⟩
private def rev3 (v : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 := fun j ↦ v j.rev
private def rev4 (e : Fin 4 → ZMod 3) : Fin 4 → ZMod 3 := fun j ↦ e j.rev

private lemma rev3_involutive : Involutive rev3 := fun v ↦ by ext j; simp [rev3]
private lemma rev4_involutive : Involutive rev4 := fun e ↦ by ext j; simp [rev4]
private def rev4Equiv : (Fin 4 → ZMod 3) ≃ (Fin 4 → ZMod 3) := rev4_involutive.toPerm

private def lpPhi (v : Fin 3 → ZMod 3) : ℤ :=
  match (v 0).val, (v 1).val, (v 2).val with
  | 0, 1, 0 | 0, 1, 1 | 0, 2, 0 | 0, 2, 2 | 1, 2, 1 | 1, 2, 2 => 1
  | 1, 1, 0 | 2, 2, 0 | 2, 2, 1 => -1
  | _, _, _ => 0

private def lpIsSpec (v : Fin 3 → ZMod 3) : Bool :=
  match (v 0).val, (v 1).val, (v 2).val with
  | 0, 1, 0 | 0, 2, 0 | 1, 2, 1 => true
  | _, _, _ => false

private def lpWeight (e : Fin 4 → ZMod 3) : ℤ :=
  1 + (lpPhi (prefix3 e) - lpPhi (suffix3 e)) - if lpIsSpec (prefix3 e) then 2 else 0

private def lpCap (e : Fin 4 → ZMod 3) : ℤ :=
  if e 0 = e 3 ∧ e 1 = e 2 then 0 else max 0 (max (lpWeight e) (lpWeight (rev4 e)))

private lemma lpCap_eq_zero_of_pal {e : Fin 4 → ZMod 3} (h : e = rev4 e) : lpCap e = 0 := by
  simp [lpCap, show e 0 = e 3 from congrFun h 0, show e 1 = e 2 from congrFun h 1]

private lemma lpCap_eq_max_of_ne_pal {e : Fin 4 → ZMod 3} (h : e ≠ rev4 e) :
    lpCap e = max 0 (max (lpWeight e) (lpWeight (rev4 e))) := by
  have hnot : ¬ (e 0 = e 3 ∧ e 1 = e 2) := fun ⟨h0, h1⟩ ↦ h (funext fun i ↦ by
    fin_cases i; exacts [h0, h1, h1.symm, h0.symm])
  simp [lpCap, hnot]

private lemma sum_lpCap_eq : (∑ e : Fin 4 → ZMod 3, lpCap e) = 48 := by
  rw [← Equiv.sum_comp (splitFinEquiv 2 2), Fintype.sum_prod_type]; decide

private lemma rev_suffix_iff_prefix_of_palindromic (v : Fin 3 → ZMod 3) (hv : rev3 v = v)
    (e : Fin 4 → ZMod 3) : suffix3 (rev4 e) = v ↔ prefix3 e = v := by
  have hsr : suffix3 (rev4 e) = rev3 (prefix3 e) := funext fun j ↦ by fin_cases j <;> rfl
  rw [hsr]
  exact ⟨fun h ↦ by rw [← rev3_involutive (prefix3 e), h, hv], fun h ↦ by rw [h, hv]⟩

private lemma sum_prefix3_indicator_eq_three (v : Fin 3 → ZMod 3) :
    (∑ e : Fin 4 → ZMod 3, if prefix3 e = v then (1 : ℤ) else 0) = 3 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  suffices (Finset.univ.filter (fun e : Fin 4 → ZMod 3 ↦ prefix3 e = v)).card = 3 by
    exact_mod_cast this
  let ext4 (x : ZMod 3) : Fin 4 → ZMod 3 := fun i ↦ if hi : i.1 < 3 then v ⟨i.1, hi⟩ else x
  have himg : Finset.univ.filter (fun e : Fin 4 → ZMod 3 ↦ prefix3 e = v) =
      Finset.univ.image ext4 := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro rfl; exact ⟨e 3, funext fun i ↦ by fin_cases i <;> rfl⟩
    · rintro ⟨x, rfl⟩; exact funext fun j ↦ by fin_cases j <;> rfl
  have hinj : Injective ext4 := fun x y hxy ↦ by simpa [ext4] using congrFun hxy 3
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

private lemma lpIsSpec_decomp :
    ∀ u : Fin 3 → ZMod 3,
      (if lpIsSpec u then (2 : ℤ) else 0) =
        2 * ((if u = ![0, 1, 0] then 1 else 0) + (if u = ![0, 2, 0] then 1 else 0) +
          (if u = ![1, 2, 1] then 1 else 0)) := by decide

private lemma period_le_thirty_of_isOrientableSequence {S : ℕ → ZMod 3}
    (hOS : IsOrientableSequence 3 4 S) : Dynamics.seqMinimalPeriod S ≤ 30 := by
  obtain ⟨hwin, hno⟩ := isOrientableSequence_iff.mp hOS
  obtain ⟨_, _, ⟨m₀, hm₀_pos, hper₀⟩, _⟩ := isWindowSequence_iff.mp hwin
  set m := Dynamics.seqMinimalPeriod S
  have hm_pos : 0 < m := Dynamics.seqMinimalPeriod_pos_of_periodic hm₀_pos hper₀
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hper : Periodic S m := Dynamics.periodic_seqMinimalPeriod S
  let W : Finset (Fin 4 → ZMod 3) := Finset.univ.image fun i : Fin m ↦ seqWindow 4 S i.1
  have hW_card : W.card = m := by
    rw [Finset.card_image_of_injective _ hwin.injective_seqWindow, Finset.card_univ,
      Fintype.card_fin]
  have hW_anti : ∀ e ∈ W, rev4 e ∉ W := fun e he hrev ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hrev
    refine hno j.1 i.1 ?_
    rw [hj]; ext idx; rw [rev4, tupleReverse_apply]
  have hshift_win : ∀ i : Fin m,
      suffix3 (seqWindow 4 S i.1) = prefix3 (seqWindow 4 S ((i.1 + 1) % m)) := fun i ↦ by
    ext j; simp only [suffix3, prefix3, seqWindow_apply]
    by_cases hi : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi]; exact congrArg S (by omega)
    · rw [show i.1 + 1 = m by omega, Nat.mod_self, zero_add,
        show i.1 + (j.1 + 1) = j.1 + m by omega, hper j.1]
  have hbal : ∀ g : (Fin 3 → ZMod 3) → ℤ,
      (∑ e ∈ W, g (suffix3 e)) = ∑ e ∈ W, g (prefix3 e) := fun g ↦ by
    rw [Finset.sum_image (fun i _ j _ h ↦ hwin.injective_seqWindow h),
      Finset.sum_image (fun i _ j _ h ↦ hwin.injective_seqWindow h)]
    simp_rw [hshift_win,
      show ∀ i : Fin m, seqWindow 4 S ((i.1 + 1) % m) =
          seqWindow 4 S ((TauCeti.cyclicShiftPerm m i).1) from
        fun i ↦ congrArg (seqWindow 4 S) (TauCeti.cyclicShiftPerm_apply_val i).symm]
    exact Equiv.sum_comp (TauCeti.cyclicShiftPerm m) fun i ↦ g (prefix3 (seqWindow 4 S i.1))
  let outZ (v : Fin 3 → ZMod 3) : ℤ := ∑ e ∈ W, if prefix3 e = v then 1 else 0
  have hout_le_one : ∀ v : Fin 3 → ZMod 3, rev3 v = v → outZ v ≤ 1 := fun v hv ↦ by
    have hin_eq : (∑ e ∈ W, if suffix3 e = v then (1 : ℤ) else 0) = outZ v :=
      hbal fun u ↦ if u = v then 1 else 0
    have hout_univ : outZ v = ∑ e : Fin 4 → ZMod 3, if e ∈ W ∧ prefix3 e = v then 1 else 0 := by
      dsimp only [outZ]; rw [← Finset.sum_filter, ← Finset.sum_filter]
      congr 1; ext e; simp [and_comm]
    have hin_univ : (∑ e ∈ W, if suffix3 e = v then (1 : ℤ) else 0) =
        ∑ e : Fin 4 → ZMod 3, if rev4 e ∈ W ∧ prefix3 e = v then 1 else 0 := by
      have h1 : (∑ e ∈ W, if suffix3 e = v then (1 : ℤ) else 0) =
          ∑ e : Fin 4 → ZMod 3, if e ∈ W ∧ suffix3 e = v then 1 else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]; congr 1; ext e; simp [and_comm]
      rw [h1, ← Equiv.sum_comp rev4Equiv]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      change (if rev4 e ∈ W ∧ suffix3 (rev4 e) = v then (1 : ℤ) else 0) = _
      simp only [rev_suffix_iff_prefix_of_palindromic v hv e]
    have hsum_le : outZ v + outZ v ≤ 3 := calc
      outZ v + outZ v = outZ v + ∑ e ∈ W, if suffix3 e = v then (1 : ℤ) else 0 := by rw [hin_eq]
      _ = ∑ e : Fin 4 → ZMod 3,
            ((if e ∈ W ∧ prefix3 e = v then (1 : ℤ) else 0) +
              (if rev4 e ∈ W ∧ prefix3 e = v then 1 else 0)) := by
          rw [hout_univ, hin_univ, ← Finset.sum_add_distrib]
      _ ≤ ∑ e : Fin 4 → ZMod 3, if prefix3 e = v then (1 : ℤ) else 0 :=
          Finset.sum_le_sum fun e _ ↦ by
            by_cases hp : prefix3 e = v
            · by_cases heW : e ∈ W
              · simp [hp, heW, hW_anti e heW]
              · by_cases hrW : rev4 e ∈ W <;> simp [hp, heW, hrW]
            · simp [hp]
      _ = 3 := sum_prefix3_indicator_eq_three v
    omega
  have hspec_le : (∑ e ∈ W, if lpIsSpec (prefix3 e) then (2 : ℤ) else 0) ≤ 6 := by
    simp_rw [lpIsSpec_decomp, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h010 := hout_le_one ![0, 1, 0] (by decide)
    have h020 := hout_le_one ![0, 2, 0] (by decide)
    have h121 := hout_le_one ![1, 2, 1] (by decide)
    dsimp only [outZ] at h010 h020 h121; linarith
  have hlow : (m : ℤ) - 6 ≤ ∑ e ∈ W, lpWeight e := by
    have hexp : (∑ e ∈ W, lpWeight e) =
        (∑ _e ∈ W, (1 : ℤ)) + ((∑ e ∈ W, lpPhi (prefix3 e)) - (∑ e ∈ W, lpPhi (suffix3 e))) -
          (∑ e ∈ W, if lpIsSpec (prefix3 e) then (2 : ℤ) else 0) := by
      simp only [lpWeight, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hexp, Finset.sum_const, hW_card, nsmul_eq_mul, mul_one, hbal lpPhi, sub_self, add_zero]
    linarith
  have hhigh : 2 * (∑ e ∈ W, lpWeight e) ≤ 48 := by
    have hW_univ : (∑ e ∈ W, lpWeight e) =
        ∑ e : Fin 4 → ZMod 3, if e ∈ W then lpWeight e else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hW_rev : (∑ e ∈ W, lpWeight e) =
        ∑ e : Fin 4 → ZMod 3, if rev4 e ∈ W then lpWeight (rev4 e) else 0 := by
      rw [hW_univ, ← Equiv.sum_comp rev4Equiv]; rfl
    calc 2 * (∑ e ∈ W, lpWeight e)
      _ = (∑ e ∈ W, lpWeight e) + (∑ e ∈ W, lpWeight e) := two_mul _
      _ = ∑ e : Fin 4 → ZMod 3,
            ((if e ∈ W then lpWeight e else 0) +
              (if rev4 e ∈ W then lpWeight (rev4 e) else 0)) := by
          nth_rw 1 [hW_univ]; rw [hW_rev, ← Finset.sum_add_distrib]
      _ ≤ ∑ e : Fin 4 → ZMod 3, lpCap e := Finset.sum_le_sum fun e _ ↦ by
          by_cases heW : e ∈ W
          · have hnr : rev4 e ∉ W := hW_anti e heW
            rw [lpCap_eq_max_of_ne_pal (fun hp : e = rev4 e ↦ hnr (hp ▸ heW))]
            simp only [heW, hnr, ↓reduceIte, add_zero]
            exact le_max_of_le_right (le_max_left _ _)
          · by_cases hrW : rev4 e ∈ W
            · rw [lpCap_eq_max_of_ne_pal (fun hp : e = rev4 e ↦ heW (hp.symm ▸ hrW))]
              simp only [heW, hrW, ↓reduceIte, zero_add]
              exact le_max_of_le_right (le_max_right _ _)
            · by_cases hpal : e = rev4 e
              · simp [heW, hrW, lpCap_eq_zero_of_pal hpal]
              · simp [heW, hrW, lpCap_eq_max_of_ne_pal hpal]
      _ = 48 := sum_lpCap_eq
  exact_mod_cast (show (m : ℤ) ≤ 30 by linarith)

/-- Exact extremal period `\lambda(4, 3) = 30` (Table 4,
`Adding_tuples_260814_w_bbl.tex:1518–1519, 1541–1542`): the maximum minimal period of a ternary
orientable sequence of order `4` is `30`. -/
theorem maxOSPeriod_four_three : maxOSPeriod 4 3 = 30 := by
  apply le_antisymm
  · let P : Set ℕ := {m : ℕ | ∃ S : ℕ → ZMod 3,
      IsOrientableSequence 3 4 S ∧ Dynamics.seqMinimalPeriod S = m}
    rw [maxOSPeriod_def]; change sSup P ≤ 30
    rcases P.eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    · exact csSup_le hne fun _ ⟨_, hOS, hper⟩ ↦ hper ▸ period_le_thirty_of_isOrientableSequence hOS
  · have heul : IsEulerianDigraph (subdigraphOfEdges (enlargedEdgeSet 3 3)) :=
      enlargedDigraph_def 3 3 ▸ isEulerianDigraph_enlargedDigraph (by decide) (by decide)
    have hlow := (exists_os_lempelPreimage_of_superset_lower (k := 3) (n := 3)
      (by decide) (by decide)
      (lowerPseudoweightEdges_subset_enlargedEdgeSet (by decide))
      (isAntinegasymmetricSet_enlargedEdgeSet (by decide)) heul).2
    rwa [example_n3_k3.2.2.2.2.2.1] at hlow

end MaxOSPeriodFourThree

end Papers.arxiv_2603_18646
