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

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.Words.DeBruijn
public import Papers.arxiv_2603_18646.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic-Shift Circuits, de Bruijn Subgraphs, and Lempel Homomorphism

This module defines the cyclic-shift circuit carriers on `Necklace (ZMod k) n`, the edge-to-arc
correspondence in `deBruijnDigraph (ZMod k) (n - 1)`, the pseudoweight subgraphs `E_k(n - 1)`,
`H_k(n - 1)`, `\mathcal{C}_k(n - 1)`, and `X_k(n - 1)`, the negasymmetric circuit strata
`N_i(n, k)` and cardinality lower bound `s_k(n - 1)`, and the Alhakim–Akinwande generalized Lempel
map `D_\beta` from `arXiv:2603.18646v2`.

## Main declarations

- `tuplePeriod`, `circuitPeriod`, `circuitEdges`, `ncard_circuitEdges`, `circuitVertices`,
  `IsNegasymmetricCircuit`, `circuitNegReverse`:
  minimal periods, edge/vertex sets, negasymmetry, and reverse-complement involution on
  `Necklace (ZMod k) n`.
- `edgeSource`, `edgeTarget`, `edgeSourceTarget_injective`, `deBruijnAdj_edgeSource_edgeTarget`,
  `subdigraphOfEdges`, `arcCount_subdigraphOfEdges`, `outDegree_subdigraphOfEdges`,
  `inDegree_subdigraphOfEdges`:
  bijective correspondence between `n`-tuple edge sets (`n ≥ 2`) and directed arcs in
  `deBruijnDigraph α (n - 1)`.
- `IsEulerianDigraph`, `IsAntinegasymmetricSet`, `IsAntisymmetricSet`, `lowerPseudoweightEdges`,
  `middlePseudoweightEdges`, `lowerDigraph`, `middleDigraph`, `middleCircuits`,
  `IsEnlargedEdgeSet`, `enlargedEdgeSet`, `isEnlargedEdgeSet_enlargedEdgeSet`, `enlargedDigraph`:
  subgraphs `E_k(n - 1)`, `H_k(n - 1)`, `\mathcal{C}_k(n - 1)`, and `X_k(n - 1)`.
- `negaCircuitSet`, `oddPart`, `sBound`, `lempelMap`, `lempelD`:
  negasymmetric circuit strata `N_i(n, k)`, lower-bound function `s_k(n - 1)`, and Lempel map.

## Source correspondence

Corresponds to `Adding_tuples_260814_w_bbl.tex`
(`arXiv:2603.18646v2`):
- Lines 184–190, 234–246 — `lowerPseudoweightEdges`, `lowerDigraph`, `middlePseudoweightEdges`,
  `middleDigraph`, `IsAntinegasymmetricSet`, `IsEulerianDigraph`.
- Lines 252–261 (Definition 2.1), 307–317 (Lemma 2.2), 352–357 (Definition 2.2), 623–634 —
  `circuitPeriod`, `circuitEdges`, `IsNegasymmetricCircuit`, `circuitNegReverse`.
- Lines 717–727 (Theorem 3.1) — `IsEnlargedEdgeSet`, `enlargedEdgeSet`, `enlargedDigraph`.
- Lines 774–777 (Definition 4.1) — `negaCircuitSet`.
- Lines 1177–1185 (Theorem 4.9) — `sBound`.
- Lines 1347–1354 (Definition 5.1) — `lempelMap`, `lempelD`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 4.4 and 5.2).
-/

public section

namespace Papers.arxiv_2603_18646

open Finset Function

/-! ### Cyclic-shift circuits `[a_0, ..., a_{n - 1}]` on `Necklace` -/

section Circuits

@[simp]
theorem necklace_mk_cyclicShift {α : Type*} {n : ℕ} (r : ℕ) (a : Fin n → α) :
    Necklace.mk (cyclicShift r a) = Necklace.mk a := by
  rw [Necklace.mk_eq_mk_iff]
  refine ⟨r, ?_⟩
  ext i
  simp [wordRotate_apply, cyclicShift_apply]

theorem necklace_mk_eq_mk_iff_exists_cyclicShift {α : Type*} {n : ℕ} {a b : Fin n → α} :
    Necklace.mk a = Necklace.mk b ↔ ∃ r : ℕ, cyclicShift r a = b := by
  constructor
  · intro h
    rw [Necklace.mk_eq_mk_iff] at h
    obtain ⟨r, rfl⟩ := h
    refine ⟨n - r % n, ?_⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Subsingleton.elim _ _
    ext i
    have h1 : wordRotate n r a = wordRotate n (r % n) a := (wordRotate_mod n r a).symm
    rw [h1, wordRotate_apply, cyclicShift_apply]
    have hpow : (TauCeti.cyclicShiftPerm n) ^ (n - r % n) =
        ((TauCeti.cyclicShiftPerm n) ^ (r % n)).symm := by
      apply Equiv.Perm.ext
      intro j
      have hmul : ((TauCeti.cyclicShiftPerm n) ^ (r % n))
          (((TauCeti.cyclicShiftPerm n) ^ (n - r % n)) j) = j := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt (Nat.mod_lt r
          (Nat.pos_of_ne_zero hn0))), TauCeti.cyclicShiftPerm_pow_self]
        rfl
      exact ((Equiv.symm_apply_eq _).mpr hmul.symm).symm
    rw [hpow]
  · rintro ⟨r, rfl⟩
    exact (necklace_mk_cyclicShift r a).symm

/-- Minimal positive period of `a : Fin n → α` under left cyclic shift. -/
noncomputable def tuplePeriod {α : Type*} {n : ℕ} (a : Fin n → α) : ℕ :=
  Function.minimalPeriod (cyclicShift 1) a

lemma tuplePeriod_def {α : Type*} {n : ℕ} (a : Fin n → α) :
    tuplePeriod a = Function.minimalPeriod (cyclicShift 1) a := by rfl

lemma isPeriodicPt_cyclicShift_max {α : Type*} {n : ℕ} (a : Fin n → α) :
    Function.IsPeriodicPt (cyclicShift 1) (max n 1) a := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Subsingleton.elim _ _
  · have hmax : max n 1 = n := max_eq_left (Nat.one_le_iff_ne_zero.mpr hn0)
    rw [hmax, Function.IsPeriodicPt, Function.IsFixedPt, cyclicShift_iterate_one,
      cyclicShift_self]

theorem tuplePeriod_pos {α : Type*} {n : ℕ} (a : Fin n → α) : 0 < tuplePeriod a :=
  (isPeriodicPt_cyclicShift_max a).minimalPeriod_pos (by positivity)

theorem tuplePeriod_dvd_iff {α : Type*} {n : ℕ} (a : Fin n → α) (c : ℕ) :
    tuplePeriod a ∣ c ↔ cyclicShift c a = a := by
  rw [tuplePeriod, ← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt,
    Function.IsFixedPt, cyclicShift_iterate_one]

theorem tuplePeriod_dvd_len {α : Type*} {n : ℕ} (a : Fin n → α) : tuplePeriod a ∣ n :=
  (tuplePeriod_dvd_iff a n).mpr (cyclicShift_self a)

theorem cyclicShift_mod_tuplePeriod {α : Type*} {n : ℕ} (r : ℕ) (a : Fin n → α) :
    cyclicShift (r % tuplePeriod a) a = cyclicShift r a := by
  conv_rhs => rw [← Nat.div_add_mod r (tuplePeriod a)]
  have hmul : ∀ q : ℕ, cyclicShift (tuplePeriod a * q) a = a := by
    intro q
    exact (tuplePeriod_dvd_iff a _).mp ⟨q, rfl⟩
  rw [Nat.add_comm, cyclicShift_add, hmul]

theorem cyclicShift_eq_cyclicShift_iff {α : Type*} {n : ℕ} (a : Fin n → α) (r₁ r₂ : ℕ) :
    cyclicShift r₁ a = cyclicShift r₂ a ↔ r₁ ≡ r₂ [MOD tuplePeriod a] := by
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · rw [eq_comm, Nat.ModEq.comm]
    exact this r₂ r₁ (le_of_not_ge hle)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [cyclicShift_add]
  constructor
  · intro h
    have hd : cyclicShift d a = a := cyclicShift_injective r₁ h.symm
    obtain ⟨q, rfl⟩ := (tuplePeriod_dvd_iff a d).mpr hd
    rw [Nat.ModEq, Nat.add_mul_mod_self_left]
  · intro hmod
    have hdvd : tuplePeriod a ∣ d := by
      have h1 : r₁ + d ≡ r₁ + 0 [MOD tuplePeriod a] := by simpa using hmod.symm
      have h2 : d ≡ 0 [MOD tuplePeriod a] := Nat.ModEq.add_left_cancel' r₁ h1
      exact Nat.dvd_of_mod_eq_zero h2
    rw [(tuplePeriod_dvd_iff a d).mp hdvd]

@[simp]
theorem tuplePeriod_cyclicShift {α : Type*} {n : ℕ} (r : ℕ) (a : Fin n → α) :
    tuplePeriod (cyclicShift r a) = tuplePeriod a := by
  rw [tuplePeriod, tuplePeriod, ← cyclicShift_iterate_one]
  exact Function.minimalPeriod_apply_iterate ⟨max n 1, by positivity,
    isPeriodicPt_cyclicShift_max a⟩ r

/-- Minimal positive period of a cyclic-shift circuit `C : Necklace α n`. -/
noncomputable def circuitPeriod {α : Type*} {n : ℕ} (C : Necklace α n) : ℕ :=
  Quotient.liftOn C tuplePeriod fun a _ hab ↦ by
    obtain ⟨r, rfl⟩ := necklace_mk_eq_mk_iff_exists_cyclicShift.mp (Quotient.sound hab)
    exact (tuplePeriod_cyclicShift r a).symm

@[simp]
lemma circuitPeriod_mk {α : Type*} {n : ℕ} (a : Fin n → α) :
    circuitPeriod (Necklace.mk a) = tuplePeriod a := by rfl

theorem necklace_exists_rep {α : Type*} {n : ℕ} (C : Necklace α n) :
    ∃ a : Fin n → α, Necklace.mk a = C := by
  obtain ⟨a, ha⟩ := Quotient.exists_rep C
  exact ⟨a, (Necklace.mk_def a).trans ha⟩

theorem circuitPeriod_pos {α : Type*} {n : ℕ} (C : Necklace α n) : 0 < circuitPeriod C := by
  obtain ⟨a, rfl⟩ := necklace_exists_rep C
  exact tuplePeriod_pos a

theorem circuitPeriod_dvd_len {α : Type*} {n : ℕ} (C : Necklace α n) : circuitPeriod C ∣ n := by
  obtain ⟨a, rfl⟩ := necklace_exists_rep C
  exact tuplePeriod_dvd_len a

/-- Set of `n`-tuples (edges) belonging to a cyclic-shift circuit `C : Necklace α n`. -/
def circuitEdges {α : Type*} {n : ℕ} (C : Necklace α n) : Set (Fin n → α) :=
  {a : Fin n → α | Necklace.mk a = C}

lemma circuitEdges_def {α : Type*} {n : ℕ} (C : Necklace α n) :
    circuitEdges C = {a : Fin n → α | Necklace.mk a = C} := by rfl

@[simp, grind =]
lemma mem_circuitEdges_iff {α : Type*} {n : ℕ} {C : Necklace α n} {a : Fin n → α} :
    a ∈ circuitEdges C ↔ Necklace.mk a = C := by rfl

/-- The number of distinct `n`-tuples in a circuit `C` equals its minimal period
`circuitPeriod C`. -/
theorem ncard_circuitEdges {α : Type*} {n : ℕ} (C : Necklace α n) :
    (circuitEdges C).ncard = circuitPeriod C := by
  obtain ⟨a, rfl⟩ := necklace_exists_rep C
  rw [circuitPeriod_mk]
  let c := tuplePeriod a
  have hc_pos : 0 < c := tuplePeriod_pos a
  have hset : circuitEdges (Necklace.mk a) = (fun r : Fin c ↦ cyclicShift r.1 a) '' Set.univ := by
    ext b
    simp only [mem_circuitEdges_iff, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · intro hb
      obtain ⟨r, rfl⟩ := necklace_mk_eq_mk_iff_exists_cyclicShift.mp hb.symm
      exact ⟨⟨r % c, Nat.mod_lt r hc_pos⟩, cyclicShift_mod_tuplePeriod r a⟩
    · rintro ⟨r, rfl⟩
      exact necklace_mk_cyclicShift r.1 a
  have hinj : Injective (fun r : Fin c ↦ cyclicShift r.1 a) := by
    intro r₁ r₂ hr
    have hmod := (cyclicShift_eq_cyclicShift_iff a r₁.1 r₂.1).mp hr
    rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hmod
    exact Fin.ext hmod
  rw [hset, Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ, Nat.card_fin]

/-- Set of `(n - 1)`-tuples (vertices) visited by a cyclic-shift circuit `C : Necklace α n`. -/
def circuitVertices {α : Type*} {n : ℕ} (C : Necklace α n) : Set (Fin (n - 1) → α) :=
  {v : Fin (n - 1) → α | ∃ a ∈ circuitEdges C, (fun i : Fin (n - 1) ↦ a ⟨i.1, by omega⟩) = v}

lemma circuitVertices_def {α : Type*} {n : ℕ} (C : Necklace α n) :
    circuitVertices C =
      {v : Fin (n - 1) → α | ∃ a ∈ circuitEdges C,
        (fun i : Fin (n - 1) ↦ a ⟨i.1, by omega⟩) = v} := by rfl

@[simp, grind =]
lemma mem_circuitVertices_iff {α : Type*} {n : ℕ} {C : Necklace α n} {v : Fin (n - 1) → α} :
    v ∈ circuitVertices C ↔
      ∃ a ∈ circuitEdges C, (fun i : Fin (n - 1) ↦ a ⟨i.1, by omega⟩) = v := by rfl

/-- A cyclic-shift circuit `C` is negasymmetric if it contains two edges `a, b`
(not necessarily distinct) with `a = -b^R`. -/
def IsNegasymmetricCircuit {k n : ℕ} (C : Necklace (ZMod k) n) : Prop :=
  ∃ a ∈ circuitEdges C, ∃ b ∈ circuitEdges C, a = -tupleReverse b

lemma isNegasymmetricCircuit_def {k n : ℕ} (C : Necklace (ZMod k) n) :
    IsNegasymmetricCircuit C =
      ∃ a ∈ circuitEdges C, ∃ b ∈ circuitEdges C, a = -tupleReverse b := by rfl

@[simp, grind =]
lemma isNegasymmetricCircuit_iff {k n : ℕ} {C : Necklace (ZMod k) n} :
    IsNegasymmetricCircuit C ↔
      ∃ a ∈ circuitEdges C, ∃ b ∈ circuitEdges C, a = -tupleReverse b := by rfl

theorem cyclicShift_one_neg_tupleReverse_cyclicShift_one {k n : ℕ} (a : Fin n → ZMod k) :
    cyclicShift 1 (-tupleReverse (cyclicShift 1 a)) = -tupleReverse a := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Subsingleton.elim _ _
  have : NeZero n := ⟨hn0⟩
  ext i
  simp only [cyclicShift_apply_mod, Pi.neg_apply, tupleReverse_apply]
  refine congrArg Neg.neg (congrArg a (Fin.ext ?_))
  simp only [Fin.val_rev]
  by_cases hi : i.1 + 1 < n
  · have hmod1 : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt hi
    have hmod2 : (n - (i.1 + 1 + 1) + 1) % n = n - (i.1 + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmod1, hmod2]
  · have hi_eq : i.1 + 1 = n := by omega
    have hmod1 : (i.1 + 1) % n = 0 := by rw [hi_eq, Nat.mod_self]
    have hmod2 : (n - 1 + 1) % n = 0 := by
      have hn1 : n - 1 + 1 = n := by omega
      rw [hn1, Nat.mod_self]
    rw [hmod1]; simp only [hmod2]; omega

private lemma necklace_mk_neg_tupleReverse_congr {k n : ℕ} {a b : Fin n → ZMod k}
    (hab : (necklaceSetoid (ZMod k) n).r a b) :
    Necklace.mk (-tupleReverse a) = Necklace.mk (-tupleReverse b) := by
  have hshift : ∀ r : ℕ,
      Necklace.mk (-tupleReverse a) = Necklace.mk (-tupleReverse (cyclicShift r a)) := by
    intro r
    induction r with
    | zero => rw [cyclicShift_zero]
    | succ r ih =>
      rw [Nat.add_comm r 1, cyclicShift_add]
      have hstep : Necklace.mk (-tupleReverse (cyclicShift 1 (cyclicShift r a))) =
          Necklace.mk (-tupleReverse (cyclicShift r a)) := by
        rw [← necklace_mk_cyclicShift 1 (-tupleReverse (cyclicShift 1 (cyclicShift r a))),
          cyclicShift_one_neg_tupleReverse_cyclicShift_one]
      exact ih.trans hstep.symm
  obtain ⟨r, rfl⟩ := necklace_mk_eq_mk_iff_exists_cyclicShift.mp (Quotient.sound hab)
  exact hshift r

/-- Reverse-complementary involution `I : [a] ↦ [-a^R]` on `Necklace (ZMod k) n`. -/
def circuitNegReverse {k n : ℕ} (C : Necklace (ZMod k) n) : Necklace (ZMod k) n :=
  Quotient.liftOn C (fun a ↦ Necklace.mk (-tupleReverse a))
    fun _ _ hab ↦ necklace_mk_neg_tupleReverse_congr hab

@[simp]
lemma circuitNegReverse_mk {k n : ℕ} (a : Fin n → ZMod k) :
    circuitNegReverse (Necklace.mk a) = Necklace.mk (-tupleReverse a) := by rfl

@[simp]
theorem circuitNegReverse_circuitNegReverse {k n : ℕ} (C : Necklace (ZMod k) n) :
    circuitNegReverse (circuitNegReverse C) = C := by
  obtain ⟨a, rfl⟩ := necklace_exists_rep C
  rw [circuitNegReverse_mk, circuitNegReverse_mk, tupleReverse_neg, neg_neg,
    tupleReverse_tupleReverse]

end Circuits

/-! ### Edge-to-arc correspondence in `deBruijnDigraph` and subdigraphs -/

section Subgraphs

/-- Source `(n - 1)`-tuple vertex `(a_0, ..., a_{n - 2})` of an `n`-tuple edge `a`. -/
def edgeSource {α : Type*} {n : ℕ} (a : Fin n → α) : DeBruijnVertex α (n - 1) :=
  (DeBruijnVertex.equivTuple α (n - 1)).symm (fun i ↦ a ⟨i.1, by omega⟩)

lemma edgeSource_def {α : Type*} {n : ℕ} (a : Fin n → α) :
    edgeSource a = (DeBruijnVertex.equivTuple α (n - 1)).symm (fun i ↦ a ⟨i.1, by omega⟩) := by
  rfl

lemma equivTuple_edgeSource {α : Type*} {n : ℕ} (a : Fin n → α) (i : Fin (n - 1)) :
    DeBruijnVertex.equivTuple α (n - 1) (edgeSource a) i = a ⟨i.1, by omega⟩ := by
  simp [edgeSource]

/-- Target `(n - 1)`-tuple vertex `(a_1, ..., a_{n - 1})` of an `n`-tuple edge `a`. -/
def edgeTarget {α : Type*} {n : ℕ} (a : Fin n → α) : DeBruijnVertex α (n - 1) :=
  (DeBruijnVertex.equivTuple α (n - 1)).symm (fun i ↦ a ⟨i.1 + 1, by omega⟩)

lemma edgeTarget_def {α : Type*} {n : ℕ} (a : Fin n → α) :
    edgeTarget a = (DeBruijnVertex.equivTuple α (n - 1)).symm (fun i ↦ a ⟨i.1 + 1, by omega⟩) :=
  by rfl

lemma equivTuple_edgeTarget {α : Type*} {n : ℕ} (a : Fin n → α) (i : Fin (n - 1)) :
    DeBruijnVertex.equivTuple α (n - 1) (edgeTarget a) i = a ⟨i.1 + 1, by omega⟩ := by
  simp [edgeTarget]

/-- Extending an `(n - 1)`-tuple vertex `u` on the right by a symbol `x : α`. -/
def extendVertexRight {α : Type*} {n : ℕ} (u : DeBruijnVertex α (n - 1)) (x : α) : Fin n → α :=
  fun i ↦ if hi : i.1 < n - 1 then DeBruijnVertex.equivTuple α (n - 1) u ⟨i.1, hi⟩ else x

lemma extendVertexRight_def {α : Type*} {n : ℕ} (u : DeBruijnVertex α (n - 1)) (x : α) :
    extendVertexRight u x =
      fun i ↦ if hi : i.1 < n - 1 then DeBruijnVertex.equivTuple α (n - 1) u ⟨i.1, hi⟩ else x := by
  rfl

/-- Extending an `(n - 1)`-tuple vertex `v` on the left by a symbol `x : α`. -/
def extendVertexLeft {α : Type*} {n : ℕ} (x : α) (v : DeBruijnVertex α (n - 1)) : Fin n → α :=
  fun i ↦ if h0 : i.1 = 0 then x
    else DeBruijnVertex.equivTuple α (n - 1) v ⟨i.1 - 1, by have := i.2; omega⟩

lemma extendVertexLeft_def {α : Type*} {n : ℕ} (x : α) (v : DeBruijnVertex α (n - 1)) :
    extendVertexLeft x v =
      fun i ↦ if h0 : i.1 = 0 then x
        else DeBruijnVertex.equivTuple α (n - 1) v ⟨i.1 - 1, by have := i.2; omega⟩ := by
  rfl

@[simp]
lemma edgeSource_extendVertexRight {α : Type*} {n : ℕ}
    (u : DeBruijnVertex α (n - 1)) (x : α) :
    edgeSource (extendVertexRight u x) = u := by
  apply (DeBruijnVertex.equivTuple α (n - 1)).injective
  ext i
  rw [equivTuple_edgeSource, extendVertexRight_def]
  simp [i.2]

@[simp]
lemma edgeTarget_extendVertexLeft {α : Type*} {n : ℕ}
    (x : α) (v : DeBruijnVertex α (n - 1)) :
    edgeTarget (extendVertexLeft x v) = v := by
  apply (DeBruijnVertex.equivTuple α (n - 1)).injective
  ext i
  rw [equivTuple_edgeTarget, extendVertexLeft_def]
  simp

/-- For `n ≥ 2`, an `n`-tuple is uniquely determined by its `(edgeSource, edgeTarget)` pair. -/
theorem edgeSourceTarget_injective {α : Type*} {n : ℕ} (hn : 2 ≤ n) :
    Injective (fun a : Fin n → α ↦ (edgeSource a, edgeTarget a)) := by
  intro a b hab
  obtain ⟨hs, ht⟩ := Prod.mk.inj hab
  ext i
  by_cases hi : i.1 < n - 1
  · have h1 := congrFun (congrArg (DeBruijnVertex.equivTuple α (n - 1)) hs) ⟨i.1, hi⟩
    rw [equivTuple_edgeSource, equivTuple_edgeSource] at h1
    exact h1
  · have hi_eq : i.1 = (n - 2) + 1 := by omega
    have h1 := congrFun (congrArg (DeBruijnVertex.equivTuple α (n - 1)) ht) ⟨n - 2, by omega⟩
    rw [equivTuple_edgeTarget, equivTuple_edgeTarget] at h1
    exact (congrArg a (Fin.ext hi_eq)).trans (h1.trans (congrArg b (Fin.ext hi_eq.symm)))

/-- For `n ≥ 2`, `(edgeSource a, edgeTarget a)` is a valid arc in `deBruijnDigraph α (n - 1)`. -/
theorem deBruijnAdj_edgeSource_edgeTarget {α : Type*} {n : ℕ} (hn : 2 ≤ n) (a : Fin n → α) :
    DeBruijnAdj (edgeSource a) (edgeTarget a) := by
  rw [deBruijnAdj_iff_drop_eq_take (by omega : 1 ≤ n - 1)]
  simp only [edgeSource, edgeTarget, DeBruijnVertex.equivTuple_symm_apply, DeBruijnVertex.val_mk]
  refine List.ext_getElem ?_ fun i h1 h2 ↦ ?_
  · simp
  · simp

/-- Subdigraph of `deBruijnDigraph α (n - 1)` induced by an edge set `E : Set (Fin n → α)`. -/
def subdigraphOfEdges {α : Type*} {n : ℕ} (E : Set (Fin n → α)) :
    Digraph (DeBruijnVertex α (n - 1)) where
  Adj u v := ∃ a ∈ E, edgeSource a = u ∧ edgeTarget a = v

@[simp, grind =]
lemma subdigraphOfEdges_adj {α : Type*} {n : ℕ} (E : Set (Fin n → α))
    (u v : DeBruijnVertex α (n - 1)) :
    (subdigraphOfEdges E).Adj u v ↔ ∃ a ∈ E, edgeSource a = u ∧ edgeTarget a = v := by rfl

theorem subdigraphOfEdges_le_deBruijnDigraph {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (E : Set (Fin n → α)) :
    subdigraphOfEdges E ≤ deBruijnDigraph α (n - 1) := by
  rintro u v ⟨a, _, rfl, rfl⟩
  rw [deBruijnDigraph_adj]
  exact deBruijnAdj_edgeSource_edgeTarget hn a

/-- For `n ≥ 2`, the arc count of `subdigraphOfEdges E` equals `E.ncard`. -/
theorem arcCount_subdigraphOfEdges {α : Type*} [Fintype α] {n : ℕ} (hn : 2 ≤ n)
    (E : Set (Fin n → α)) :
    (subdigraphOfEdges E).arcCount = E.ncard := by
  rw [Digraph.arcCount_eq_ncard]
  have harc : (subdigraphOfEdges E).arcSet = (fun a ↦ (edgeSource a, edgeTarget a)) '' E := by
    ext ⟨u, v⟩
    simp [Digraph.mem_arcSet_iff]
  rw [harc, Set.ncard_image_of_injective E (edgeSourceTarget_injective hn)]

/-- For `n ≥ 2`, the out-degree of `u` in `subdigraphOfEdges E` equals the number of edges in `E`
with source `u` (equivalently, symbols `x : α` with `extendVertexRight u x ∈ E`). -/
theorem outDegree_subdigraphOfEdges {α : Type*} [Fintype α] {n : ℕ} (hn : 2 ≤ n)
    (E : Set (Fin n → α)) (u : DeBruijnVertex α (n - 1)) :
    (subdigraphOfEdges E).outDegree u = {a ∈ E | edgeSource a = u}.ncard ∧
      (subdigraphOfEdges E).outDegree u = {x : α | extendVertexRight u x ∈ E}.ncard := by
  rw [Digraph.outDegree_eq_ncard]
  have hbij : {a ∈ E | edgeSource a = u} =
      extendVertexRight u '' {x : α | extendVertexRight u x ∈ E} := by
    ext a
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨haE, rfl⟩
      have heq : extendVertexRight (edgeSource a) (a ⟨n - 1, by omega⟩) = a := by
        ext i
        rw [extendVertexRight_def]
        by_cases hi : i.1 < n - 1
        · simp only [hi, ↓reduceDIte, equivTuple_edgeSource]
        · have hi_eq : i.1 = n - 1 := by omega
          simp only [hi, ↓reduceDIte]
          exact congrArg a (Fin.ext hi_eq.symm)
      exact ⟨a ⟨n - 1, by omega⟩, heq.symm ▸ haE, heq⟩
    · rintro ⟨x, hxE, rfl⟩
      exact ⟨hxE, edgeSource_extendVertexRight u x⟩
  have hinj_ext : Injective (extendVertexRight u) := by
    intro x y hxy
    have h := congrFun hxy ⟨n - 1, by omega⟩
    simpa [extendVertexRight] using h
  have hout : (subdigraphOfEdges E).outNeighborSet u =
      (fun x ↦ edgeTarget (extendVertexRight u x)) '' {x : α | extendVertexRight u x ∈ E} := by
    have hout1 :
        (subdigraphOfEdges E).outNeighborSet u = edgeTarget '' {a ∈ E | edgeSource a = u} := by
      ext v
      simp [Digraph.mem_outNeighborSet_iff, and_assoc]
    rw [hout1, hbij, Set.image_image]
  have hinj_targ : Injective (fun x : α ↦ edgeTarget (extendVertexRight u x)) := by
    intro x y hxy
    have hs : edgeSource (extendVertexRight u x) = edgeSource (extendVertexRight u y) := by
      rw [edgeSource_extendVertexRight, edgeSource_extendVertexRight]
    exact hinj_ext (edgeSourceTarget_injective hn (Prod.ext hs hxy))
  have hdeg2 : ((subdigraphOfEdges E).outNeighborSet u).ncard =
      {x : α | extendVertexRight u x ∈ E}.ncard := by
    rw [hout, Set.ncard_image_of_injective _ hinj_targ]
  refine ⟨?_, hdeg2⟩
  rw [hdeg2, hbij, Set.ncard_image_of_injective _ hinj_ext]

/-- For `n ≥ 2`, the in-degree of `v` in `subdigraphOfEdges E` equals the number of edges in `E`
with target `v` (equivalently, symbols `x : α` with `extendVertexLeft x v ∈ E`). -/
theorem inDegree_subdigraphOfEdges {α : Type*} [Fintype α] {n : ℕ} (hn : 2 ≤ n)
    (E : Set (Fin n → α)) (v : DeBruijnVertex α (n - 1)) :
    (subdigraphOfEdges E).inDegree v = {a ∈ E | edgeTarget a = v}.ncard ∧
      (subdigraphOfEdges E).inDegree v = {x : α | extendVertexLeft x v ∈ E}.ncard := by
  rw [Digraph.inDegree_eq_ncard]
  have hbij : {a ∈ E | edgeTarget a = v} =
      (fun x ↦ extendVertexLeft x v) '' {x : α | extendVertexLeft x v ∈ E} := by
    ext a
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨haE, rfl⟩
      have heq : extendVertexLeft (a ⟨0, by omega⟩) (edgeTarget a) = a := by
        ext i
        rw [extendVertexLeft_def]
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceDIte]
          exact congrArg a (Fin.ext h0.symm)
        · simp only [h0, ↓reduceDIte, equivTuple_edgeTarget]
          exact congrArg a (Fin.ext (by dsimp; omega))
      exact ⟨a ⟨0, by omega⟩, heq.symm ▸ haE, heq⟩
    · rintro ⟨x, hxE, rfl⟩
      exact ⟨hxE, edgeTarget_extendVertexLeft x v⟩
  have hinj_ext : Injective (fun x : α ↦ extendVertexLeft x v) := by
    intro x y hxy
    have h := congrFun hxy ⟨0, by omega⟩
    simpa [extendVertexLeft] using h
  have hin : (subdigraphOfEdges E).inNeighborSet v =
      (fun x ↦ edgeSource (extendVertexLeft x v)) '' {x : α | extendVertexLeft x v ∈ E} := by
    have hin1 :
        (subdigraphOfEdges E).inNeighborSet v = edgeSource '' {a ∈ E | edgeTarget a = v} := by
      ext u
      simp only [Digraph.mem_inNeighborSet_iff, subdigraphOfEdges_adj, Set.mem_image]
      constructor
      · rintro ⟨a, haE, rfl, rfl⟩
        exact ⟨a, ⟨haE, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨haE, rfl⟩, rfl⟩
        exact ⟨a, haE, rfl, rfl⟩
    rw [hin1, hbij, Set.image_image]
  have hinj_src : Injective (fun x : α ↦ edgeSource (extendVertexLeft x v)) := by
    intro x y hxy
    have ht : edgeTarget (extendVertexLeft x v) = edgeTarget (extendVertexLeft y v) := by
      rw [edgeTarget_extendVertexLeft, edgeTarget_extendVertexLeft]
    exact hinj_ext (edgeSourceTarget_injective hn (Prod.ext hxy ht))
  have hdeg2 : ((subdigraphOfEdges E).inNeighborSet v).ncard =
      {x : α | extendVertexLeft x v ∈ E}.ncard := by
    rw [hin, Set.ncard_image_of_injective _ hinj_src]
  refine ⟨?_, hdeg2⟩
  rw [hdeg2, hbij, Set.ncard_image_of_injective _ hinj_ext]

/-- Disjoint edge sets induce degree-additive subdigraphs for `n ≥ 2`. -/
theorem degree_subdigraphOfEdges_union {α : Type*} [Fintype α] {n : ℕ} (hn : 2 ≤ n)
    {E₁ E₂ : Set (Fin n → α)} (hdisj : Disjoint E₁ E₂) (v : DeBruijnVertex α (n - 1)) :
    (subdigraphOfEdges (E₁ ∪ E₂)).outDegree v =
        (subdigraphOfEdges E₁).outDegree v + (subdigraphOfEdges E₂).outDegree v ∧
      (subdigraphOfEdges (E₁ ∪ E₂)).inDegree v =
        (subdigraphOfEdges E₁).inDegree v + (subdigraphOfEdges E₂).inDegree v := by
  constructor
  · rw [(outDegree_subdigraphOfEdges hn (E₁ ∪ E₂) v).1,
      (outDegree_subdigraphOfEdges hn E₁ v).1, (outDegree_subdigraphOfEdges hn E₂ v).1]
    have hunion : {a ∈ E₁ ∪ E₂ | edgeSource a = v} =
        {a ∈ E₁ | edgeSource a = v} ∪ {a ∈ E₂ | edgeSource a = v} := by
      ext a; simp [or_and_right]
    rw [hunion, Set.ncard_union_eq (hdisj.mono (Set.sep_subset _ _) (Set.sep_subset _ _))
      (Set.toFinite _) (Set.toFinite _)]
  · rw [(inDegree_subdigraphOfEdges hn (E₁ ∪ E₂) v).1,
      (inDegree_subdigraphOfEdges hn E₁ v).1, (inDegree_subdigraphOfEdges hn E₂ v).1]
    have hunion : {a ∈ E₁ ∪ E₂ | edgeTarget a = v} =
        {a ∈ E₁ | edgeTarget a = v} ∪ {a ∈ E₂ | edgeTarget a = v} := by
      ext a; simp [or_and_right]
    rw [hunion, Set.ncard_union_eq (hdisj.mono (Set.sep_subset _ _) (Set.sep_subset _ _))
      (Set.toFinite _) (Set.toFinite _)]

/-- A finite digraph `D` is Eulerian if it is balanced and admits a closed Eulerian trail
traversing every arc of `D` exactly once. -/
def IsEulerianDigraph {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  D.IsBalanced ∧ ∃ v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom v v, D.IsEulerianTrail p

lemma isEulerianDigraph_def {V : Type*} [Fintype V] (D : Digraph V) :
    IsEulerianDigraph D =
      (D.IsBalanced ∧ ∃ v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom v v, D.IsEulerianTrail p) := by rfl

@[simp, grind =]
lemma isEulerianDigraph_iff {V : Type*} [Fintype V] {D : Digraph V} :
    IsEulerianDigraph D ↔
      D.IsBalanced ∧ ∃ v : V, ∃ p : TauCeti.ArrowWalk D.AdjHom v v, D.IsEulerianTrail p := by rfl

/-- Edge-set antinegasymmetry: no two edges `a, b ∈ E` satisfy `a = -b^R`. -/
def IsAntinegasymmetricSet {k n : ℕ} (E : Set (Fin n → ZMod k)) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, a ≠ -tupleReverse b

lemma isAntinegasymmetricSet_def {k n : ℕ} (E : Set (Fin n → ZMod k)) :
    IsAntinegasymmetricSet E = ∀ a ∈ E, ∀ b ∈ E, a ≠ -tupleReverse b := by rfl

@[simp, grind =]
lemma isAntinegasymmetricSet_iff {k n : ℕ} {E : Set (Fin n → ZMod k)} :
    IsAntinegasymmetricSet E ↔ ∀ a ∈ E, ∀ b ∈ E, a ≠ -tupleReverse b := by rfl

/-- Edge-set antisymmetry: no two edges `a, b ∈ E` satisfy `a = b^R`. -/
def IsAntisymmetricSet {α : Type*} {n : ℕ} (E : Set (Fin n → α)) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, a ≠ tupleReverse b

lemma isAntisymmetricSet_def {α : Type*} {n : ℕ} (E : Set (Fin n → α)) :
    IsAntisymmetricSet E = ∀ a ∈ E, ∀ b ∈ E, a ≠ tupleReverse b := by rfl

@[simp, grind =]
lemma isAntisymmetricSet_iff {α : Type*} {n : ℕ} {E : Set (Fin n → α)} :
    IsAntisymmetricSet E ↔ ∀ a ∈ E, ∀ b ∈ E, a ≠ tupleReverse b := by rfl

/-- Edge set `E_k(n - 1)` of `k`-ary `n`-tuples with pseudoweight strictly below `k n / 2`. -/
def lowerPseudoweightEdges (k n : ℕ) : Set (Fin n → ZMod k) :=
  {a : Fin n → ZMod k | pseudoweight a < (k : ℚ) * n / 2}

lemma lowerPseudoweightEdges_def (k n : ℕ) :
    lowerPseudoweightEdges k n = {a : Fin n → ZMod k | pseudoweight a < (k : ℚ) * n / 2} := by
  rfl

@[simp, grind =]
lemma mem_lowerPseudoweightEdges_iff {k n : ℕ} {a : Fin n → ZMod k} :
    a ∈ lowerPseudoweightEdges k n ↔ pseudoweight a < (k : ℚ) * n / 2 := by rfl

/-- Edge set `H_k(n - 1)` of `k`-ary `n`-tuples with pseudoweight equal to `k n / 2`. -/
def middlePseudoweightEdges (k n : ℕ) : Set (Fin n → ZMod k) :=
  {a : Fin n → ZMod k | pseudoweight a = (k : ℚ) * n / 2}

lemma middlePseudoweightEdges_def (k n : ℕ) :
    middlePseudoweightEdges k n = {a : Fin n → ZMod k | pseudoweight a = (k : ℚ) * n / 2} := by
  rfl

@[simp, grind =]
lemma mem_middlePseudoweightEdges_iff {k n : ℕ} {a : Fin n → ZMod k} :
    a ∈ middlePseudoweightEdges k n ↔ pseudoweight a = (k : ℚ) * n / 2 := by rfl

/-- Subgraph of `B_k(n - 1)` with edge set `E_k(n - 1)`. -/
def lowerDigraph (k n : ℕ) : Digraph (DeBruijnVertex (ZMod k) (n - 1)) :=
  subdigraphOfEdges (lowerPseudoweightEdges k n)

lemma lowerDigraph_def (k n : ℕ) :
    lowerDigraph k n = subdigraphOfEdges (lowerPseudoweightEdges k n) := by rfl

@[simp]
lemma lowerDigraph_adj (k n : ℕ) (u v : DeBruijnVertex (ZMod k) (n - 1)) :
    (lowerDigraph k n).Adj u v ↔
      ∃ a ∈ lowerPseudoweightEdges k n, edgeSource a = u ∧ edgeTarget a = v := by rfl

/-- Subgraph of `B_k(n - 1)` with edge set `H_k(n - 1)`. -/
def middleDigraph (k n : ℕ) : Digraph (DeBruijnVertex (ZMod k) (n - 1)) :=
  subdigraphOfEdges (middlePseudoweightEdges k n)

lemma middleDigraph_def (k n : ℕ) :
    middleDigraph k n = subdigraphOfEdges (middlePseudoweightEdges k n) := by rfl

@[simp]
lemma middleDigraph_adj (k n : ℕ) (u v : DeBruijnVertex (ZMod k) (n - 1)) :
    (middleDigraph k n).Adj u v ↔
      ∃ a ∈ middlePseudoweightEdges k n, edgeSource a = u ∧ edgeTarget a = v := by rfl

/-- Partition `\mathcal{C}_k(n - 1)` of `H_k(n - 1)` into cyclic-shift circuits. -/
def middleCircuits (k n : ℕ) : Set (Necklace (ZMod k) n) :=
  Necklace.mk '' middlePseudoweightEdges k n

lemma middleCircuits_def (k n : ℕ) :
    middleCircuits k n = Necklace.mk '' middlePseudoweightEdges k n := by rfl

@[simp, grind =]
lemma mem_middleCircuits_iff {k n : ℕ} {C : Necklace (ZMod k) n} :
    C ∈ middleCircuits k n ↔ ∃ a ∈ middlePseudoweightEdges k n, Necklace.mk a = C := by rfl

/-- `X` is a valid enlarged edge set `X_k(n - 1)` if it equals `E_k(n - 1)` together with the
edges of a transversal `T` selecting one circuit from each reverse-complementary pair
`{C, circuitNegReverse C}` of non-negasymmetric circuits in `\mathcal{C}_k(n - 1)`. -/
def IsEnlargedEdgeSet (k n : ℕ) (X : Set (Fin n → ZMod k)) : Prop :=
  ∃ T : Set (Necklace (ZMod k) n),
    (∀ C ∈ T, C ∈ middleCircuits k n ∧ ¬ IsNegasymmetricCircuit C) ∧
    (∀ C ∈ middleCircuits k n, ¬ IsNegasymmetricCircuit C →
      (C ∈ T ↔ circuitNegReverse C ∉ T)) ∧
    X = lowerPseudoweightEdges k n ∪ ⋃ C ∈ T, circuitEdges C

lemma isEnlargedEdgeSet_def (k n : ℕ) (X : Set (Fin n → ZMod k)) :
    IsEnlargedEdgeSet k n X =
      ∃ T : Set (Necklace (ZMod k) n),
        (∀ C ∈ T, C ∈ middleCircuits k n ∧ ¬ IsNegasymmetricCircuit C) ∧
        (∀ C ∈ middleCircuits k n, ¬ IsNegasymmetricCircuit C →
          (C ∈ T ↔ circuitNegReverse C ∉ T)) ∧
        X = lowerPseudoweightEdges k n ∪ ⋃ C ∈ T, circuitEdges C := by rfl

private noncomputable def necklaceMinCode {k n : ℕ} (C : Necklace (ZMod k) n) : ℕ :=
  sInf ((fun a : Fin n → ZMod k ↦ ∑ i : Fin n, (a i).val * (k + 1) ^ i.1) '' circuitEdges C)

/-- Canonical enlarged edge set `X_k(n - 1)` selecting the smaller base-`(k + 1)` representative
code from each reverse-complementary pair of non-negasymmetric circuits in
`\mathcal{C}_k(n - 1)`. -/
noncomputable def enlargedEdgeSet (k n : ℕ) : Set (Fin n → ZMod k) :=
  lowerPseudoweightEdges k n ∪
    ⋃ C ∈ {C ∈ middleCircuits k n |
      ¬ IsNegasymmetricCircuit C ∧ necklaceMinCode C < necklaceMinCode (circuitNegReverse C)},
      circuitEdges C

/-- Canonical enlarged edge set `enlargedEdgeSet k n` satisfies `IsEnlargedEdgeSet k n` when
`k ≥ 1`. -/
theorem isEnlargedEdgeSet_enlargedEdgeSet {k n : ℕ} (hk : 1 ≤ k) :
    IsEnlargedEdgeSet k n (enlargedEdgeSet k n) := by
  have : NeZero k := ⟨by omega⟩
  refine ⟨{C ∈ middleCircuits k n |
    ¬ IsNegasymmetricCircuit C ∧ necklaceMinCode C < necklaceMinCode (circuitNegReverse C)},
    fun C hC ↦ ⟨hC.1, hC.2.1⟩, fun C hC hnn ↦ ?_, rfl⟩
  obtain ⟨a, rfl⟩ := necklace_exists_rep C
  have hnn' : ¬ IsNegasymmetricCircuit (circuitNegReverse (Necklace.mk a)) := by
    rintro ⟨u, hu, v, hv, huv⟩
    apply hnn
    refine ⟨-tupleReverse u, ?_, -tupleReverse v, ?_, ?_⟩
    · rw [mem_circuitEdges_iff] at hu ⊢
      have h1 := congrArg circuitNegReverse hu
      simpa using h1
    · rw [mem_circuitEdges_iff] at hv ⊢
      have h1 := congrArg circuitNegReverse hv
      simpa using h1
    · rw [huv, tupleReverse_neg, neg_neg, tupleReverse_tupleReverse]
  have hmc : circuitNegReverse (Necklace.mk a) ∈ middleCircuits k n := by
    obtain ⟨b, hb, hba⟩ := hC
    refine ⟨-tupleReverse b, ?_, ?_⟩
    · rw [mem_middlePseudoweightEdges_iff] at hb ⊢
      by_cases hk2 : 2 ≤ k
      · rw [pseudoweight_neg hk2, pseudoweight_tupleReverse, hb]; ring
      · have hk1 : k = 1 := by omega
        subst hk1
        have : Subsingleton (Fin n → ZMod 1) := inferInstance
        rw [Subsingleton.elim (-tupleReverse b) b, hb]
    · have h1 := congrArg circuitNegReverse hba
      simpa using h1
  have hne_code : necklaceMinCode (Necklace.mk a) ≠
      necklaceMinCode (circuitNegReverse (Necklace.mk a)) := by
    intro heq
    let code : (Fin n → ZMod k) → ℕ := fun x ↦ ∑ i : Fin n, (x i).val * (k + 1) ^ i.1
    have hcode_inj : Injective code := by
      intro x y hxy
      have haux : ∀ m : ℕ, ∀ f g : Fin m → ℕ, (∀ i, f i < k + 1) → (∀ i, g i < k + 1) →
          (∑ i : Fin m, f i * (k + 1) ^ i.1) = (∑ i : Fin m, g i * (k + 1) ^ i.1) → f = g := by
        intro m
        induction m with
        | zero => intro f g _ _ _; exact Subsingleton.elim f g
        | succ m ih =>
          intro f g hf hg hsum
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
          simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
          simp_rw [← mul_assoc, mul_comm _ (k + 1), mul_assoc, ← Finset.mul_sum] at hsum
          have hf0 : f 0 < k + 1 := hf 0
          have hg0 : g 0 < k + 1 := hg 0
          have hmod := congrArg (· % (k + 1)) hsum
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hf0, Nat.mod_eq_of_lt hg0] at hmod
          have htail : (∑ i : Fin m, f i.succ * (k + 1) ^ i.1) =
              ∑ i : Fin m, g i.succ * (k + 1) ^ i.1 := by
            have hmul : (k + 1) * ∑ i : Fin m, f i.succ * (k + 1) ^ i.1 =
                (k + 1) * ∑ i : Fin m, g i.succ * (k + 1) ^ i.1 := by omega
            exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
          have hfg := ih (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i ↦ hf i.succ)
            (fun i ↦ hg i.succ) htail
          ext i
          refine Fin.cases hmod (fun j ↦ congrFun hfg j) i
      have hval_eq := haux n (fun i ↦ (x i).val) (fun i ↦ (y i).val)
        (fun i ↦ Nat.lt_succ_of_lt (x i).val_lt) (fun i ↦ Nat.lt_succ_of_lt (y i).val_lt) hxy
      ext i
      exact ZMod.val_injective k (congrFun hval_eq i)
    have hne1 : (code '' circuitEdges (Necklace.mk a)).Nonempty :=
      ⟨code a, a, rfl, rfl⟩
    have hne2 : (code '' circuitEdges (circuitNegReverse (Necklace.mk a))).Nonempty :=
      ⟨code (-tupleReverse a), -tupleReverse a, by simp, rfl⟩
    obtain ⟨u, hu, hcu⟩ := Nat.sInf_mem hne1
    obtain ⟨v, hv, hcv⟩ := Nat.sInf_mem hne2
    have huv : u = v := hcode_inj (hcu.trans (heq.trans hcv.symm))
    subst huv
    rw [mem_circuitEdges_iff] at hu
    rw [circuitNegReverse_mk, mem_circuitEdges_iff] at hv
    obtain ⟨s, hs⟩ := necklace_mk_eq_mk_iff_exists_cyclicShift.mp (hu.symm.trans hv)
    exact hnn ⟨cyclicShift s a, necklace_mk_cyclicShift s a, a, rfl, hs⟩
  simp only [Set.mem_ofPred_eq, circuitNegReverse_circuitNegReverse, hC, hmc, hnn, hnn',
    not_false_eq_true, true_and]
  constructor
  · intro hlt hgt
    omega
  · intro hngen
    exact Nat.lt_of_le_of_ne (Nat.not_lt.mp hngen) hne_code

/-- Subdigraph of `B_k(n - 1)` induced by `enlargedEdgeSet k n`. -/
noncomputable def enlargedDigraph (k n : ℕ) : Digraph (DeBruijnVertex (ZMod k) (n - 1)) :=
  subdigraphOfEdges (enlargedEdgeSet k n)

lemma enlargedDigraph_def (k n : ℕ) :
    enlargedDigraph k n = subdigraphOfEdges (enlargedEdgeSet k n) := by rfl

/-- Stratum `N_i(n, k)` of negasymmetric circuits in `\mathcal{C}_k(n - 1)` containing exactly `i`
negasymmetric `n`-tuples. -/
def negaCircuitSet (i n k : ℕ) : Set (Necklace (ZMod k) n) :=
  {C ∈ middleCircuits k n |
    IsNegasymmetricCircuit C ∧ {a ∈ circuitEdges C | IsNegasymmetricTuple a}.ncard = i}

lemma negaCircuitSet_def (i n k : ℕ) :
    negaCircuitSet i n k = {C ∈ middleCircuits k n |
      IsNegasymmetricCircuit C ∧ {a ∈ circuitEdges C | IsNegasymmetricTuple a}.ncard = i} := by
  rfl

@[simp, grind =]
lemma mem_negaCircuitSet_iff {i n k : ℕ} {C : Necklace (ZMod k) n} :
    C ∈ negaCircuitSet i n k ↔ C ∈ middleCircuits k n ∧ IsNegasymmetricCircuit C ∧
      {a ∈ circuitEdges C | IsNegasymmetricTuple a}.ncard = i := by rfl

/-- Odd part `m` of a positive integer `n = 2^t m`. -/
def oddPart : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then oddPart ((n + 1) / 2) else n + 1

/-- For `n > 0`, `oddPart n` is odd and `n = 2 ^ t * oddPart n` for some `t : ℕ`. -/
theorem exists_pow_two_mul_oddPart {n : ℕ} (hn : 0 < n) :
    Odd (oddPart n) ∧ ∃ t : ℕ, n = 2 ^ t * oddPart n := by
  revert hn
  refine Nat.strongRecOn n fun m ih hm ↦ ?_
  rcases m with _ | m'
  · omega
  · simp only [oddPart]
    split_ifs with hev
    · obtain ⟨hodd, t, ht⟩ := ih ((m' + 1) / 2) (by omega) (by omega)
      refine ⟨hodd, t + 1, ?_⟩
      rw [pow_succ', mul_assoc, ← ht]
      omega
    · exact ⟨Nat.odd_iff.mpr (by omega), 0, by simp⟩

/-- If `n = 2 ^ t * m` with `Odd m`, then `oddPart n` = `m`. -/
theorem oddPart_eq_of_pow_two_mul_odd {n t m : ℕ} (hm : Odd m) (hn : n = 2 ^ t * m) :
    oddPart n = m := by
  subst hn
  induction t with
  | zero =>
    rw [pow_zero, one_mul]
    obtain ⟨r, rfl⟩ := hm
    rw [oddPart.eq_def]
    dsimp only
    split_ifs with h
    · omega
    · rfl
  | succ t ih =>
    have hpos : 0 < 2 ^ (t + 1) * m := by
      obtain ⟨r, rfl⟩ := hm; positivity
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hq' : q + 1 = 2 * (2 ^ t * m) := by
      have : 2 ^ (t + 1) * m = 2 * (2 ^ t * m) := by rw [pow_succ']; ring
      omega
    rw [hq, oddPart.eq_def]
    dsimp only
    split_ifs with hmod
    · have hdiv : (q + 1) / 2 = 2 ^ t * m := by omega
      rw [hdiv, ih]
    · omega

/-- Lower-bound function `s_k(n - 1)` from Theorem 4.9
(`Adding_tuples_260814_w_bbl.tex:1177–1185`). -/
noncomputable def sBound (k n : ℕ) : ℤ :=
  ((k : ℤ) ^ n -
      (n : ℤ) * (((negaCircuitSet 0 n k).ncard : ℤ) + ((negaCircuitSet 2 n k).ncard : ℤ)) -
      (oddPart n : ℤ) * (((negaCircuitSet 1 n k).ncard : ℤ) - (parityFactor k : ℤ)) -
      (parityFactor k : ℤ)) / 2

lemma sBound_def (k n : ℕ) :
    sBound k n = ((k : ℤ) ^ n -
      (n : ℤ) * (((negaCircuitSet 0 n k).ncard : ℤ) + ((negaCircuitSet 2 n k).ncard : ℤ)) -
      (oddPart n : ℤ) * (((negaCircuitSet 1 n k).ncard : ℤ) - (parityFactor k : ℤ)) -
      (parityFactor k : ℤ)) / 2 := by rfl

/-- Generalized Lempel map `D_\beta : (ZMod k)^{m + 1} → (ZMod k)^m` of Alhakim and Akinwande. -/
def lempelMap {k m : ℕ} (β : (ZMod k)ˣ) (a : Fin (m + 1) → ZMod k) : Fin m → ZMod k :=
  fun i ↦ (β : ZMod k) * (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩)

lemma lempelMap_def {k m : ℕ} (β : (ZMod k)ˣ) (a : Fin (m + 1) → ZMod k) :
    lempelMap β a = fun i ↦ (β : ZMod k) * (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) := by
  rfl

@[simp, grind =]
lemma lempelMap_apply {k m : ℕ} (β : (ZMod k)ˣ) (a : Fin (m + 1) → ZMod k) (i : Fin m) :
    lempelMap β a i = (β : ZMod k) * (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) := by rfl

/-- Specialization `D = D_1` of the Lempel map for `\beta = 1`. -/
def lempelD {k m : ℕ} (a : Fin (m + 1) → ZMod k) : Fin m → ZMod k :=
  lempelMap 1 a

lemma lempelD_def {k m : ℕ} (a : Fin (m + 1) → ZMod k) : lempelD a = lempelMap 1 a := by rfl

@[simp, grind =]
lemma lempelD_apply {k m : ℕ} (a : Fin (m + 1) → ZMod k) (i : Fin m) :
    lempelD a i = a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩ := by
  simp [lempelD]

end Subgraphs

end Papers.arxiv_2603_18646
