module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jincheng Guan, Shuai Shao, Ke Shi, "An LP
   Algorithm for Counting Eulerian Orientations Through the Lens of Quasi-polymorphism",
   arXiv:2607.27961, https://arxiv.org/abs/2607.27961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27961.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairwise Opposite Variables, `EO^𝒜`/`EO^𝒫` Lifting, and Counterexample

This module formalizes Section 2.3 (Lemmas 2.13 and 2.15, and Remark 2.16) of
Jincheng Guan, Shuai Shao, and Ke Shi, *"An LP Algorithm for Counting Eulerian Orientations
Through the Lens of Quasi-polymorphism"* (`arXiv:2607.27961`,
`main.tex`).

## Main definitions

- `Papers.arxiv_2607_27961.findPairingMate`: explicit polynomial-time column-partitioning
  pairing function on `Fin (2 * d)` given a nonempty finite list of bit strings.
- `Papers.arxiv_2607_27961.remark216Sig`, `remark216Subspace`: the 6-variable signature and
  affine subspace from Remark 2.16.

## Main results

- `exists_perfectPairing_of_isAffine_hwEq` and `findPerfectPairing_spec` (Lemma 2.13,
  ): every affine subset `S ⊆ HW^=` lies inside `{0, 1}^M` for a
  perfect pairing `M`, constructed explicitly by column partitioning.
- `exists_affineForms_eq_of_isAffineSet`: every affine subspace of `(Fin r → ZMod 2)` is the
  solution set of a finite system of affine linear equations over `ZMod 2`.
- `exists_superset_isClassP_of_isEOClassP`, `exists_superset_isClassA_of_isEOClassA`,
  `isClassA_restrict_of_isEOClassA` (Lemma 2.15, ).
- `remark216Sig_isClassP`, `remark216Sig_isEOClassP`, `remark216Subspace_isAffine`,
  `not_isClassP_restrict_remark216Sig` (Remark 2.16).
-/

public section

namespace Papers.arxiv_2607_27961

open Finset

/-! ### 1. Character Orthogonality and Perfect Pairings (Lemma 2.13) -/

private def defaultMate (d : ℕ) (i : Fin (2 * d)) : Fin (2 * d) :=
  if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩

private theorem defaultMate_involutive (d : ℕ) : Function.Involutive (defaultMate d) := by
  intro i
  ext
  unfold defaultMate
  by_cases h : i.val % 2 = 0
  · simp [h]
    have hodd : (i.val + 1) % 2 ≠ 0 := by omega
    simp [hodd]
  · simp [h]
    have heven : (i.val - 1) % 2 = 0 := by omega
    simp [heven]
    omega

private theorem defaultMate_ne_self (d : ℕ) (i : Fin (2 * d)) : defaultMate d i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  unfold defaultMate at hval
  by_cases h0 : i.val % 2 = 0
  · simp [h0] at hval
  · simp [h0] at hval
    omega

/-- The trivial adjacent pairing `(0 ↔ 1, 2 ↔ 3, ..., 2d-2 ↔ 2d-1)` on `Fin (2 * d)`. -/
def defaultPerfectPairing (d : ℕ) : PerfectPairing d where
  mate := (defaultMate_involutive d).toPerm (defaultMate d)
  involutive := defaultMate_involutive d
  no_fixed := defaultMate_ne_self d

/-- Multiplicative character value `(-1)^x ∈ {-1, 1}` for `x : ZMod 2`. -/
private def chiBit (x : ZMod 2) : ℝ :=
  if x = 0 then 1 else -1

private theorem chiBit_add (x y : ZMod 2) : chiBit (x + y) = chiBit x * chiBit y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
    simp [chiBit, show (1 : ZMod 2) + 1 = 0 by decide]

private theorem sum_chiBit_eq_zero_of_hwEq {d : ℕ} {α : Fin (2 * d) → ZMod 2}
    (hα : α ∈ hwEq d) : ∑ i : Fin (2 * d), chiBit (α i) = 0 := by
  have hterm : ∀ i : Fin (2 * d), chiBit (α i) = 1 - 2 * ((α i).val : ℝ) := fun i ↦ by
    rcases zmod2_eq_zero_or_one (α i) with h | h
    · simp [chiBit, h]
    · simp [chiBit, h, show (1 : ZMod 2).val = 1 by decide]
      norm_num
  have hsum :
      ∑ i : Fin (2 * d), chiBit (α i) =
        (2 * d : ℝ) - 2 * (hammingWeight α : ℝ) := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, hammingWeight_eq_sum_val, Nat.cast_sum]
    push_cast
    ring
  rw [hsum, mem_hwEq_iff.mp hα]
  ring

private theorem list_getD_eq_getElem {α : Type*} (l : List α) {n : ℕ} (h : n < l.length) (d : α) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Column-equivalence predicate on coordinates `i, j : Fin (2 * d)` with respect to a reference
point `α₀` and a list of points `rows`: `i` and `j` vary identically across all `r ∈ rows`. -/
def sameCol {d : ℕ} (rows : List (Fin (2 * d) → ZMod 2)) (α₀ : Fin (2 * d) → ZMod 2)
    (i j : Fin (2 * d)) : Bool :=
  rows.all fun r ↦ decide (r i + α₀ i = r j + α₀ j)

theorem sameCol_eq_true_iff {d : ℕ} {rows : List (Fin (2 * d) → ZMod 2)}
    {α₀ : Fin (2 * d) → ZMod 2} {i j : Fin (2 * d)} :
    sameCol rows α₀ i j = true ↔ ∀ r ∈ rows, r i + α₀ i = r j + α₀ j := by
  simp [sameCol]

theorem sameCol_refl {d : ℕ} (rows : List (Fin (2 * d) → ZMod 2))
    (α₀ : Fin (2 * d) → ZMod 2) (i : Fin (2 * d)) : sameCol rows α₀ i i = true := by
  rw [sameCol_eq_true_iff]
  intro _ _
  rfl

theorem sameCol_symm {d : ℕ} {rows : List (Fin (2 * d) → ZMod 2)}
    {α₀ : Fin (2 * d) → ZMod 2} {i j : Fin (2 * d)} (h : sameCol rows α₀ i j = true) :
    sameCol rows α₀ j i = true := by
  rw [sameCol_eq_true_iff] at h ⊢
  intro r hr
  exact (h r hr).symm

theorem sameCol_trans {d : ℕ} {rows : List (Fin (2 * d) → ZMod 2)}
    {α₀ : Fin (2 * d) → ZMod 2} {i j k : Fin (2 * d)}
    (h1 : sameCol rows α₀ i j = true) (h2 : sameCol rows α₀ j k = true) :
    sameCol rows α₀ i k = true := by
  rw [sameCol_eq_true_iff] at h1 h2 ⊢
  intro r hr
  exact (h1 r hr).trans (h2 r hr)

/-- Sorted list of coordinates in the same column class as `i` that take bit `b` at `α₀`. -/
def colClassWithBit {d : ℕ} (rows : List (Fin (2 * d) → ZMod 2)) (α₀ : Fin (2 * d) → ZMod 2)
    (i : Fin (2 * d)) (b : ZMod 2) : List (Fin (2 * d)) :=
  (List.finRange (2 * d)).filter fun k ↦ sameCol rows α₀ k i && decide (α₀ k = b)

/-- Equation lemma for `colClassWithBit`. -/
theorem colClassWithBit_eq {d : ℕ} (rows : List (Fin (2 * d) → ZMod 2))
    (α₀ : Fin (2 * d) → ZMod 2) (i : Fin (2 * d)) (b : ZMod 2) :
    colClassWithBit rows α₀ i b =
      (List.finRange (2 * d)).filter fun k ↦ sameCol rows α₀ k i && decide (α₀ k = b) := by rfl

/-- Given a nonempty list of vectors `rows` whose elements form an affine subset of `HW^=`,
`findPairingMate rows α₀ i` pairs each coordinate `i` with the matching coordinate of opposite
bit in the same column equivalence class. -/
def findPairingMate {d : ℕ} (rows : List (Fin (2 * d) → ZMod 2)) (α₀ : Fin (2 * d) → ZMod 2)
    (i : Fin (2 * d)) : Fin (2 * d) :=
  let zeros := colClassWithBit rows α₀ i 0
  let ones := colClassWithBit rows α₀ i 1
  if α₀ i = 0 then
    ones.getD (zeros.idxOf i) i
  else
    zeros.getD (ones.idxOf i) i

/-- Equation lemma for `findPairingMate`. -/
theorem findPairingMate_eq {d : ℕ} (rows : List (Fin (2 * d) → ZMod 2))
    (α₀ : Fin (2 * d) → ZMod 2) (i : Fin (2 * d)) :
    findPairingMate rows α₀ i =
      if α₀ i = 0 then
        (colClassWithBit rows α₀ i 1).getD ((colClassWithBit rows α₀ i 0).idxOf i) i
      else
        (colClassWithBit rows α₀ i 0).getD ((colClassWithBit rows α₀ i 1).idxOf i) i := by rfl

/-- Key character-orthogonality balance lemma: when `rows` enumerates an affine subset `S ⊆ HW^=`
containing `α₀`, within every column equivalence class the number of `0`-coordinates at `α₀`
equals the number of `1`-coordinates at `α₀`. -/
theorem length_colClassWithBit_zero_eq_one {d : ℕ} {rows : List (Fin (2 * d) → ZMod 2)}
    {α₀ : Fin (2 * d) → ZMod 2} (haff : IsAffineSet {r | r ∈ rows})
    (hhw : {r | r ∈ rows} ⊆ hwEq d) (hα₀ : α₀ ∈ rows) (j : Fin (2 * d)) :
    (colClassWithBit rows α₀ j 0).length = (colClassWithBit rows α₀ j 1).length := by
  classical
  let S : Set (Fin (2 * d) → ZMod 2) := {r | r ∈ rows}
  have hα₀S : α₀ ∈ S := hα₀
  let L : Finset (Fin (2 * d) → ZMod 2) := Finset.univ.filter fun v ↦ α₀ + v ∈ S
  have h0L : (0 : Fin (2 * d) → ZMod 2) ∈ L := by
    simp [L, hα₀S]
  have hL_add : ∀ u ∈ L, ∀ v ∈ L, u + v ∈ L := by
    intro u hu v hv
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
    have hcl := (isAffineSet_iff_xor3_closed.mp haff) (α₀ + u) hu α₀ hα₀S (α₀ + v) hv
    have heq : (α₀ + u) + α₀ + (α₀ + v) = α₀ + (u + v) := by
      ext k
      simp only [Pi.add_apply]
      have h11 : α₀ k + α₀ k = 0 := zmod2_add_self (α₀ k)
      calc
        α₀ k + u k + α₀ k + (α₀ k + v k) = (α₀ k + α₀ k) + (α₀ k + (u k + v k)) := by ring
        _ = α₀ k + (u k + v k) := by rw [h11, zero_add]
    rwa [← heq]
  have hsum_zero :
      ∑ k : Fin (2 * d), chiBit (α₀ k) * ∑ v ∈ L, chiBit (v k + v j) = 0 := by
    have hswap :
        ∑ k : Fin (2 * d), chiBit (α₀ k) * ∑ v ∈ L, chiBit (v k + v j) =
          ∑ v ∈ L, chiBit (v j) * ∑ k : Fin (2 * d), chiBit ((α₀ + v) k) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.add_apply, chiBit_add]
      ring
    rw [hswap]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [sum_chiBit_eq_zero_of_hwEq (hhw hv), mul_zero]
  have hinner : ∀ k : Fin (2 * d),
      ∑ v ∈ L, chiBit (v k + v j) =
        if sameCol rows α₀ k j = true then (L.card : ℝ) else 0 := by
    intro k
    have hiff : sameCol rows α₀ k j = true ↔ ∀ v ∈ L, v k = v j := by
      rw [sameCol_eq_true_iff]
      constructor
      · intro h v hv
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hr := h (α₀ + v) hv
        simp only [Pi.add_apply] at hr
        have hcancel : ∀ a b : ZMod 2, a + b + a = b := fun a b ↦ by
          rw [add_right_comm, zmod2_add_self, zero_add]
        rwa [hcancel, hcancel] at hr
      · intro h r hr
        have hv : r + α₀ ∈ L := by
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : α₀ + (r + α₀) = r := by
            ext i; simp only [Pi.add_apply]; rw [add_left_comm, zmod2_add_self, add_zero]
          change α₀ + (r + α₀) ∈ rows
          rwa [heq]
        exact h (r + α₀) hv
    split_ifs with hsame
    · have hv_eq : ∀ v ∈ L, chiBit (v k + v j) = 1 := fun v hv ↦ by
        rw [hiff.mp hsame v hv, zmod2_add_self]
        rfl
      rw [Finset.sum_congr rfl hv_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    · have hnot : ¬ ∀ v ∈ L, v k = v j := mt hiff.mpr hsame
      push Not at hnot
      obtain ⟨w, hwL, hwne⟩ := hnot
      have hwkj : w k + w j = 1 := by
        rcases zmod2_eq_zero_or_one (w k) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (w j) with h2 | h2
        · exact absurd (h1.trans h2.symm) hwne
        · simp [h1, h2]
        · simp [h1, h2]
        · exact absurd (h1.trans h2.symm) hwne
      have hchi_w : chiBit (w k + w j) = -1 := by
        rw [hwkj]
        simp [chiBit]
      have hneg : ∑ v ∈ L, chiBit (v k + v j) = - ∑ v ∈ L, chiBit (v k + v j) := by
        calc
          ∑ v ∈ L, chiBit (v k + v j)
            = ∑ v ∈ L, chiBit ((v + w) k + (v + w) j) := by
                refine Finset.sum_bij (fun v _ ↦ v + w) ?_ ?_ ?_ ?_
                · intro v hv; exact hL_add v hv w hwL
                · intro v₁ _ v₂ _ h
                  ext i
                  have hi := congrFun h i
                  simp only [Pi.add_apply] at hi
                  calc
                    v₁ i = v₁ i + w i + w i := by rw [add_assoc, zmod2_add_self, add_zero]
                    _ = v₂ i + w i + w i := by rw [hi]
                    _ = v₂ i := by rw [add_assoc, zmod2_add_self, add_zero]
                · intro v hv
                  refine ⟨v + w, hL_add v hv w hwL, ?_⟩
                  ext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
                · intro v _
                  simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
          _ = ∑ v ∈ L, -(chiBit (v k + v j)) := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                have hrearr : (v + w) k + (v + w) j = (v k + v j) + (w k + w j) := by
                  simp only [Pi.add_apply]; ring
                rw [hrearr, chiBit_add, hchi_w, mul_neg_one]
          _ = - ∑ v ∈ L, chiBit (v k + v j) := by rw [Finset.sum_neg_distrib]
      linarith
  simp_rw [hinner] at hsum_zero
  have hLpos : (0 : ℝ) < L.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0L⟩)
  have hclass_sum :
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * d) ↦ sameCol rows α₀ k j = true),
        chiBit (α₀ k) = 0 := by
    have hmul :
        (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * d) ↦ sameCol rows α₀ k j = true),
          chiBit (α₀ k)) * (L.card : ℝ) = 0 := by
      rw [Finset.sum_mul, Finset.sum_filter]
      simpa only [mul_ite, mul_zero] using hsum_zero
    exact (mul_eq_zero.mp hmul).resolve_right hLpos.ne'
  have hcard_eq :
      (Finset.univ.filter fun k : Fin (2 * d) ↦
          sameCol rows α₀ k j = true ∧ α₀ k = 0).card =
        (Finset.univ.filter fun k : Fin (2 * d) ↦
          sameCol rows α₀ k j = true ∧ α₀ k = 1).card := by
    have hsub :
        ∀ k : Fin (2 * d),
          chiBit (α₀ k) =
            (if α₀ k = 0 then (1 : ℝ) else 0) - (if α₀ k = 1 then 1 else 0) := fun k ↦ by
      rcases zmod2_eq_zero_or_one (α₀ k) with h | h <;> simp [chiBit, h]
    have hEq := hclass_sum
    simp_rw [hsub, Finset.sum_sub_distrib] at hEq
    have h0 :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * d) ↦ sameCol rows α₀ k j = true),
            (if α₀ k = 0 then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun k : Fin (2 * d) ↦
            sameCol rows α₀ k j = true ∧ α₀ k = 0).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * d) ↦ sameCol rows α₀ k j = true),
            (if α₀ k = 1 then (1 : ℝ) else 0) =
          ((Finset.univ.filter fun k : Fin (2 * d) ↦
            sameCol rows α₀ k j = true ∧ α₀ k = 1).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h0, h1] at hEq
    have hcast :
        ((Finset.univ.filter fun k : Fin (2 * d) ↦
            sameCol rows α₀ k j = true ∧ α₀ k = 0).card : ℝ) =
          ((Finset.univ.filter fun k : Fin (2 * d) ↦
            sameCol rows α₀ k j = true ∧ α₀ k = 1).card : ℝ) := by
      linarith
    exact_mod_cast hcast
  have hlen : ∀ b : ZMod 2,
      (colClassWithBit rows α₀ j b).length =
        (Finset.univ.filter fun k : Fin (2 * d) ↦
          sameCol rows α₀ k j = true ∧ α₀ k = b).card := by
    intro b
    unfold colClassWithBit
    have hnd : ((List.finRange (2 * d)).filter
        fun k ↦ sameCol rows α₀ k j && decide (α₀ k = b)).Nodup :=
      (List.nodup_finRange (2 * d)).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext k
    simp
  rw [hlen 0, hlen 1]
  exact hcard_eq

private theorem colClassWithBit_congr {d : ℕ} {rows : List (Fin (2 * d) → ZMod 2)}
    {α₀ : Fin (2 * d) → ZMod 2} {i j : Fin (2 * d)} (h : sameCol rows α₀ i j = true)
    (b : ZMod 2) : colClassWithBit rows α₀ i b = colClassWithBit rows α₀ j b := by
  unfold colClassWithBit
  refine List.filter_congr fun k _ ↦ ?_
  have hb : sameCol rows α₀ k i = sameCol rows α₀ k j := by
    rw [Bool.eq_iff_iff]
    exact ⟨fun hki ↦ sameCol_trans hki h, fun hkj ↦ sameCol_trans hkj (sameCol_symm h)⟩
  rw [hb]

private theorem mem_colClassWithBit {d : ℕ} {rows : List (Fin (2 * d) → ZMod 2)}
    {α₀ : Fin (2 * d) → ZMod 2} {i k : Fin (2 * d)} {b : ZMod 2}
    (hk : k ∈ colClassWithBit rows α₀ i b) :
    sameCol rows α₀ k i = true ∧ α₀ k = b := by
  simp only [colClassWithBit, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hk
  exact hk.2

/-- Correctness of the explicit column-partitioning pairing `findPairingMate` (algorithmic half of
Lemma 2.13): whenever `rows` is an affine subset of `HW^=` containing `α₀`, `findPairingMate`
defines a valid `PerfectPairing d` whose opposite-pair set `{0, 1}^M` contains every `r ∈ rows`. -/
def findPerfectPairing {d : ℕ} (rows : List (Fin (2 * d) → ZMod 2))
    (α₀ : Fin (2 * d) → ZMod 2) (haff : IsAffineSet {r | r ∈ rows})
    (hhw : {r | r ∈ rows} ⊆ hwEq d) (hα₀ : α₀ ∈ rows) : PerfectPairing d :=
  have hlen : ∀ i, (colClassWithBit rows α₀ i 0).length = (colClassWithBit rows α₀ i 1).length :=
    length_colClassWithBit_zero_eq_one haff hhw hα₀
  have hmem_self : ∀ i, i ∈ colClassWithBit rows α₀ i (α₀ i) := fun i ↦ by
    simp [colClassWithBit, List.mem_finRange, sameCol_refl]
  have hsame : ∀ i, sameCol rows α₀ (findPairingMate rows α₀ i) i = true := fun i ↦ by
    unfold findPairingMate
    split_ifs with h0
    · have hi : i ∈ colClassWithBit rows α₀ i 0 := h0 ▸ hmem_self i
      have hidx : (colClassWithBit rows α₀ i 0).idxOf i < (colClassWithBit rows α₀ i 1).length := by
        rw [← hlen i]; exact List.idxOf_lt_length_of_mem hi
      rw [list_getD_eq_getElem _ hidx]
      exact (mem_colClassWithBit (List.getElem_mem hidx)).1
    · have h1 : α₀ i = 1 := (zmod2_ne_zero_iff (α₀ i)).mp h0
      have hi : i ∈ colClassWithBit rows α₀ i 1 := h1 ▸ hmem_self i
      have hidx : (colClassWithBit rows α₀ i 1).idxOf i < (colClassWithBit rows α₀ i 0).length := by
        rw [hlen i]; exact List.idxOf_lt_length_of_mem hi
      rw [list_getD_eq_getElem _ hidx]
      exact (mem_colClassWithBit (List.getElem_mem hidx)).1
  have hopp : ∀ i, α₀ (findPairingMate rows α₀ i) ≠ α₀ i := fun i ↦ by
    unfold findPairingMate
    split_ifs with h0
    · have hi : i ∈ colClassWithBit rows α₀ i 0 := h0 ▸ hmem_self i
      have hidx : (colClassWithBit rows α₀ i 0).idxOf i < (colClassWithBit rows α₀ i 1).length := by
        rw [← hlen i]; exact List.idxOf_lt_length_of_mem hi
      rw [list_getD_eq_getElem _ hidx]
      have hbit := (mem_colClassWithBit (List.getElem_mem hidx)).2
      rw [hbit, h0]
      exact one_ne_zero
    · have h1 : α₀ i = 1 := (zmod2_ne_zero_iff (α₀ i)).mp h0
      have hi : i ∈ colClassWithBit rows α₀ i 1 := h1 ▸ hmem_self i
      have hidx : (colClassWithBit rows α₀ i 1).idxOf i < (colClassWithBit rows α₀ i 0).length := by
        rw [hlen i]; exact List.idxOf_lt_length_of_mem hi
      rw [list_getD_eq_getElem _ hidx]
      have hbit := (mem_colClassWithBit (List.getElem_mem hidx)).2
      rw [hbit, h1]
      exact zero_ne_one
  have hinv : Function.Involutive (findPairingMate rows α₀) := fun i ↦ by
    set j := findPairingMate rows α₀ i
    have hj_same : sameCol rows α₀ j i = true := hsame i
    have hz_eq : colClassWithBit rows α₀ j 0 = colClassWithBit rows α₀ i 0 :=
      colClassWithBit_congr hj_same 0
    have ho_eq : colClassWithBit rows α₀ j 1 = colClassWithBit rows α₀ i 1 :=
      colClassWithBit_congr hj_same 1
    have hnd0 : (colClassWithBit rows α₀ i 0).Nodup := (List.nodup_finRange (2 * d)).filter _
    have hnd1 : (colClassWithBit rows α₀ i 1).Nodup := (List.nodup_finRange (2 * d)).filter _
    by_cases h0 : α₀ i = 0
    · have hi : i ∈ colClassWithBit rows α₀ i 0 := h0 ▸ hmem_self i
      have hidx : (colClassWithBit rows α₀ i 0).idxOf i < (colClassWithBit rows α₀ i 1).length := by
        rw [← hlen i]; exact List.idxOf_lt_length_of_mem hi
      have hj_def : j = (colClassWithBit rows α₀ i 1)[(colClassWithBit rows α₀ i 0).idxOf i] := by
        simp only [j, findPairingMate, h0, ↓reduceIte, list_getD_eq_getElem _ hidx]
      have hj1 : α₀ j ≠ 0 := by rw [← h0]; exact hopp i
      change findPairingMate rows α₀ j = i
      simp only [findPairingMate, hj1, ↓reduceIte, hz_eq, ho_eq]
      have hidx_j : (colClassWithBit rows α₀ i 1).idxOf j =
          (colClassWithBit rows α₀ i 0).idxOf i := by
        rw [hj_def]
        exact List.Nodup.idxOf_getElem hnd1 _ hidx
      rw [hidx_j]
      have hidx0 : (colClassWithBit rows α₀ i 0).idxOf i < (colClassWithBit rows α₀ i 0).length :=
        List.idxOf_lt_length_of_mem hi
      rw [list_getD_eq_getElem _ hidx0, List.getElem_idxOf]
    · have h1 : α₀ i = 1 := (zmod2_ne_zero_iff (α₀ i)).mp h0
      have hi : i ∈ colClassWithBit rows α₀ i 1 := h1 ▸ hmem_self i
      have hidx : (colClassWithBit rows α₀ i 1).idxOf i < (colClassWithBit rows α₀ i 0).length := by
        rw [hlen i]; exact List.idxOf_lt_length_of_mem hi
      have hj_def : j = (colClassWithBit rows α₀ i 0)[(colClassWithBit rows α₀ i 1).idxOf i] := by
        simp only [j, findPairingMate, h0, ↓reduceIte, list_getD_eq_getElem _ hidx]
      have hj0 : α₀ j = 0 := by
        rcases zmod2_eq_zero_or_one (α₀ j) with h | h
        · exact h
        · exact absurd (h.trans h1.symm) (hopp i)
      change findPairingMate rows α₀ j = i
      simp only [findPairingMate, hj0, ↓reduceIte, hz_eq, ho_eq]
      have hidx_j : (colClassWithBit rows α₀ i 0).idxOf j =
          (colClassWithBit rows α₀ i 1).idxOf i := by
        rw [hj_def]
        exact List.Nodup.idxOf_getElem hnd0 _ hidx
      rw [hidx_j]
      have hidx1 : (colClassWithBit rows α₀ i 1).idxOf i < (colClassWithBit rows α₀ i 1).length :=
        List.idxOf_lt_length_of_mem hi
      rw [list_getD_eq_getElem _ hidx1, List.getElem_idxOf]
  { mate := hinv.toPerm (findPairingMate rows α₀)
    involutive := hinv
    no_fixed := fun i h ↦ hopp i (congrArg α₀ h) }

/-- The mate map of `findPerfectPairing` agrees pointwise with `findPairingMate`. -/
theorem findPerfectPairing_mate {d : ℕ} (rows : List (Fin (2 * d) → ZMod 2))
    (α₀ : Fin (2 * d) → ZMod 2) (haff : IsAffineSet {r | r ∈ rows})
    (hhw : {r | r ∈ rows} ⊆ hwEq d) (hα₀ : α₀ ∈ rows) (i : Fin (2 * d)) :
    (findPerfectPairing rows α₀ haff hhw hα₀).mate i = findPairingMate rows α₀ i := by rfl

/-- The pairing returned by `findPerfectPairing` contains every row of `rows` in `{0, 1}^M`. -/
theorem findPerfectPairing_spec {d : ℕ} (rows : List (Fin (2 * d) → ZMod 2))
    (α₀ : Fin (2 * d) → ZMod 2) (haff : IsAffineSet {r | r ∈ rows})
    (hhw : {r | r ∈ rows} ⊆ hwEq d) (hα₀ : α₀ ∈ rows) :
    ∀ r ∈ rows, r ∈ pairingSet (findPerfectPairing rows α₀ haff hhw hα₀) := by
  intro r hr
  rw [mem_pairingSet_iff]
  intro i
  have hlen := length_colClassWithBit_zero_eq_one haff hhw hα₀ i
  have hmem_self : i ∈ colClassWithBit rows α₀ i (α₀ i) := by
    simp [colClassWithBit, List.mem_finRange, sameCol_refl]
  change r (findPairingMate rows α₀ i) ≠ r i
  have hboth : sameCol rows α₀ (findPairingMate rows α₀ i) i = true ∧
      α₀ (findPairingMate rows α₀ i) ≠ α₀ i := by
    unfold findPairingMate
    split_ifs with h0
    · have hi : i ∈ colClassWithBit rows α₀ i 0 := h0 ▸ hmem_self
      have hidx : (colClassWithBit rows α₀ i 0).idxOf i < (colClassWithBit rows α₀ i 1).length := by
        rw [← hlen]; exact List.idxOf_lt_length_of_mem hi
      rw [list_getD_eq_getElem _ hidx]
      have hget := mem_colClassWithBit (List.getElem_mem hidx)
      exact ⟨hget.1, by rw [hget.2, h0]; exact one_ne_zero⟩
    · have h1 : α₀ i = 1 := (zmod2_ne_zero_iff (α₀ i)).mp h0
      have hi : i ∈ colClassWithBit rows α₀ i 1 := h1 ▸ hmem_self
      have hidx : (colClassWithBit rows α₀ i 1).idxOf i < (colClassWithBit rows α₀ i 0).length := by
        rw [hlen]; exact List.idxOf_lt_length_of_mem hi
      rw [list_getD_eq_getElem _ hidx]
      have hget := mem_colClassWithBit (List.getElem_mem hidx)
      exact ⟨hget.1, by rw [hget.2, h1]; exact zero_ne_one⟩
  have heq := (sameCol_eq_true_iff.mp hboth.1) r hr
  intro hreq
  rw [hreq] at heq
  exact hboth.2 (add_left_cancel heq)

/-- **Lemma 2.13** (, cited from Cai–Fu–Shao 2020 and proved
directly here): for any affine subset `S ⊆ HW^=` of `{0, 1}^{2d}`, there exists a perfect
pairing `M` of the `2d` variables such that `S ⊆ {0, 1}^M`. -/
theorem exists_perfectPairing_of_isAffine_hwEq {d : ℕ} {S : Set (Fin (2 * d) → ZMod 2)}
    (haff : IsAffineSet S) (hhw : S ⊆ hwEq d) :
    ∃ M : PerfectPairing d, S ⊆ pairingSet M := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨α₀, hα₀⟩ := hne
    let rows : List (Fin (2 * d) → ZMod 2) := (Finset.univ.filter (· ∈ S)).toList
    have hset : {r | r ∈ rows} = S := by
      ext r
      simp [rows, Finset.mem_toList]
    have haff' : IsAffineSet {r | r ∈ rows} := hset.symm ▸ haff
    have hhw' : {r | r ∈ rows} ⊆ hwEq d := hset.symm ▸ hhw
    have hα₀' : α₀ ∈ rows := by
      rw [← Set.mem_ofPred_eq (p := (· ∈ rows)), hset]
      exact hα₀
    refine ⟨findPerfectPairing rows α₀ haff' hhw' hα₀', fun r hr ↦ ?_⟩
    have hr' : r ∈ rows := by
      rw [← Set.mem_ofPred_eq (p := (· ∈ rows)), hset]
      exact hr
    exact findPerfectPairing_spec rows α₀ haff' hhw' hα₀' r hr'
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨defaultPerfectPairing d, Set.empty_subset _⟩

/-- **Lemma 2.13** (signature form): if an EO signature `f` admits `⊕_3` as a polymorphism, then
there exists a perfect pairing `M` such that `S(f) ⊆ {0, 1}^M`. -/
theorem exists_perfectPairing_of_isPolXor3 {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ}
    (heo : IsEOSignature f) (hpol : IsPolXor3 f) :
    ∃ M : PerfectPairing d, Function.support f ⊆ pairingSet M :=
  exists_perfectPairing_of_isAffine_hwEq (isPolXor3_iff_isAffineSet.mp hpol)
    (isEOSignature_iff.mp heo)

/-! ### 2. Affine Linear Systems and `EO^𝒜` / `EO^𝒫` Lifting (Lemma 2.15) -/

/-- Every affine subset `T ⊆ (Fin r → ZMod 2)` is the common zero set of a finite family of
affine linear forms over `ZMod 2`. -/
theorem exists_affineForms_eq_of_isAffineSet {r : ℕ} {T : Set (Fin r → ZMod 2)}
    (hT : IsAffineSet T) :
    ∃ (k : ℕ) (B : Fin k → AffineForm r),
      T = {x : Fin r → ZMod 2 | ∀ j : Fin k, (B j).eval x = 0} := by
  classical
  by_cases hne : T.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    let L : Submodule (ZMod 2) (Fin r → ZMod 2) :=
      { carrier := {v | v + p₀ ∈ T}
        zero_mem' := by simpa using hp₀
        add_mem' := fun {u v} hu hv ↦ by
          have h := (isAffineSet_iff_xor3_closed.mp hT) (u + p₀) hu p₀ hp₀ (v + p₀) hv
          have heq : (u + p₀) + p₀ + (v + p₀) = (u + v) + p₀ := by
            ext i; simp only [Pi.add_apply]
            have h11 : p₀ i + p₀ i = 0 := zmod2_add_self (p₀ i)
            calc u i + p₀ i + p₀ i + (v i + p₀ i) = (p₀ i + p₀ i) + (u i + v i + p₀ i) := by ring
              _ = u i + v i + p₀ i := by rw [h11, zero_add]
          rwa [Set.mem_ofPred_eq, ← heq]
        smul_mem' := fun c {v} hv ↦ by
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simpa using hp₀
          · simpa using hv }
    let ann : Finset (Fin r → ZMod 2) :=
      Finset.univ.filter fun φ ↦ ∀ v ∈ L, ∑ i : Fin r, φ i * v i = 0
    let e := ann.equivFin
    refine ⟨ann.card, fun j ↦ ⟨(e.symm j).1, ∑ i : Fin r, (e.symm j).1 i * p₀ i⟩, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, AffineForm.eval_eq]
    constructor
    · intro hx j
      have hxv : x + p₀ ∈ L := by
        change (x + p₀) + p₀ ∈ T
        have heq : (x + p₀) + p₀ = x := by
          ext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
        rwa [heq]
      have hφ : ∀ v ∈ L, ∑ i : Fin r, (e.symm j).1 i * v i = 0 :=
        (Finset.mem_filter.mp (e.symm j).2).2
      have hzero := hφ (x + p₀) hxv
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at hzero
      exact hzero
    · intro hall
      by_contra hxnot
      have hxv_not : x + p₀ ∉ L := by
        intro hmem
        have hmem' : (x + p₀) + p₀ ∈ T := hmem
        have heq : (x + p₀) + p₀ = x := by
          ext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
        exact hxnot (heq ▸ hmem')
      -- Construct a linear functional vanishing on `L` and nonzero at `x + p₀` via complement
      -- projection onto a complementary subspace `M`.
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨M, hcompl⟩ := Submodule.exists_isCompl L
      let proj : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
        M.subtype.comp (Submodule.projectionOnto M L hcompl.symm)
      have hproj_L : ∀ v ∈ L, proj v = 0 := fun v hv ↦ by
        simp [proj, Submodule.projectionOnto_apply_right hcompl.symm ⟨v, hv⟩]
      have hproj_ne : proj (x + p₀) ≠ 0 := by
        intro h0
        have hker : x + p₀ ∈ LinearMap.ker (Submodule.projectionOnto M L hcompl.symm) := by
          rw [LinearMap.mem_ker]
          exact M.injective_subtype (by simpa [proj] using h0)
        rw [Submodule.ker_projectionOnto hcompl.symm] at hker
        exact hxv_not hker
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hproj_ne
      let f : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj k₀).comp proj
      have hfL : ∀ v ∈ L, f v = 0 := fun v hv ↦ by
        simp [f, hproj_L v hv]
      have hfne : f (x + p₀) ≠ 0 := hk₀
      let φ : Fin r → ZMod 2 := fun i ↦ f (Pi.single i 1)
      have hf_eq : ∀ w : Fin r → ZMod 2, f w = ∑ i : Fin r, φ i * w i := fun w ↦ by
        have hw : w = ∑ i : Fin r, w i • Pi.single i (1 : ZMod 2) := by
          ext i
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hw]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hφ_mem : φ ∈ ann := by
        simp only [ann, Finset.mem_filter, Finset.mem_univ, true_and]
        intro v hv
        rw [← hf_eq v, hfL v hv]
      have hj := hall (e ⟨φ, hφ_mem⟩)
      rw [Equiv.symm_apply_apply] at hj
      have hfxp : f (x + p₀) = 0 := by
        rw [hf_eq (x + p₀)]
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        exact hj
      exact hfne hfxp
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨1, fun _ ↦ ⟨0, 1⟩, ?_⟩
    ext x
    simp [AffineForm.eval_eq]

/-- **Lemma 2.15** (, `EO^𝒫` case): if `f ∈ EO^𝒫` and
`T ⊆ S(f)` is affine, there exists `T' ⊇ T` (in fact `T' = {0, 1}^M ∩ S(f)` with `T ⊆ T' ⊆ S(f)`)
such that `f|_{T'} ∈ 𝒫`. -/
theorem exists_superset_isClassP_of_isEOClassP {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ}
    (hf : IsEOClassP f) {T : Set (Fin (2 * d) → ZMod 2)}
    (hTaff : IsAffineSet T) (hTsub : T ⊆ Function.support f) :
    ∃ T' : Set (Fin (2 * d) → ZMod 2), T ⊆ T' ∧ T' ⊆ Function.support f ∧
      IsClassP (Set.indicator T' f) := by
  obtain ⟨hEO, hpairP⟩ := isEOClassP_iff.mp hf
  obtain ⟨M, hM⟩ := exists_perfectPairing_of_isAffine_hwEq hTaff
    (hTsub.trans (isEOSignature_iff.mp hEO))
  refine ⟨pairingSet M ∩ Function.support f, Set.subset_inter hM hTsub, Set.inter_subset_right, ?_⟩
  have hind : Set.indicator (pairingSet M ∩ Function.support f) f =
      Set.indicator (pairingSet M) f := by
    ext x
    by_cases hm : x ∈ pairingSet M
    · by_cases hs : x ∈ Function.support f
      · rw [Set.indicator_of_mem (Set.mem_inter hm hs), Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem (fun (h : x ∈ pairingSet M ∩ Function.support f) ↦ hs h.2),
          Set.indicator_of_mem hm]
        exact (not_not.mp hs).symm
    · rw [Set.indicator_of_notMem (fun (h : x ∈ pairingSet M ∩ Function.support f) ↦ hm h.1),
        Set.indicator_of_notMem hm]
  rw [hind]
  exact hpairP M

/-- **Lemma 2.15** (, `EO^𝒜` sharp case): if `f ∈ EO^𝒜` and
`T ⊆ S(f)` is affine, then `f|_T ∈ 𝒜` directly (i.e., `T'` can be taken to be `T` itself). -/
theorem isClassA_restrict_of_isEOClassA {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ}
    (hf : IsEOClassA f) {T : Set (Fin (2 * d) → ZMod 2)}
    (hTaff : IsAffineSet T) (hTsub : T ⊆ Function.support f) :
    IsClassA (Set.indicator T f) := by
  obtain ⟨hEO, hpairA⟩ := isEOClassA_iff.mp hf
  obtain ⟨M, hM⟩ := exists_perfectPairing_of_isAffine_hwEq hTaff
    (hTsub.trans (isEOSignature_iff.mp hEO))
  have hfM : IsClassA (Set.indicator (pairingSet M) f) := hpairA M
  obtain ⟨kB, B, hB⟩ := exists_affineForms_eq_of_isAffineSet hTaff
  rw [isClassA_iff] at hfM ⊢
  rcases hfM with hzero | ⟨c, hc, kA, A, m, ℓ, hrep⟩
  · left
    ext x
    by_cases hx : x ∈ T
    · have h0 := congrFun hzero x
      rw [Set.indicator_of_mem (hM hx)] at h0
      rw [Set.indicator_of_mem hx, h0]
    · rw [Set.indicator_of_notMem hx]
      rfl
  · right
    refine ⟨c, hc, kA + kB, Fin.append A B, m, ℓ, fun x ↦ ?_⟩
    have hiffB : x ∈ T ↔ ∀ j : Fin kB, (B j).eval x = 0 := by
      rw [hB]; rfl
    have hiffAB :
        (∀ j : Fin (kA + kB), (Fin.append A B j).eval x = 0) ↔
          (∀ j : Fin kA, (A j).eval x = 0) ∧ (∀ j : Fin kB, (B j).eval x = 0) := by
      constructor
      · intro h
        exact ⟨fun j ↦ by simpa [Fin.append_left] using h (Fin.castAdd kB j),
          fun j ↦ by simpa [Fin.append_right] using h (Fin.natAdd kA j)⟩
      · rintro ⟨hA, hB'⟩ j
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
        · simpa [Fin.append_left] using hA i
        · simpa [Fin.append_right] using hB' i
    by_cases hxT : x ∈ T
    · have hxM : x ∈ pairingSet M := hM hxT
      have hfx : f x =
          if ∀ j : Fin kA, (A j).eval x = 0 then
            c * Complex.I ^ (∑ t : Fin m, ((ℓ t).eval x).val)
          else 0 := by
        simpa [Set.indicator_of_mem hxM] using hrep x
      rw [Set.indicator_of_mem hxT, hfx]
      have hBx : ∀ j : Fin kB, (B j).eval x = 0 := hiffB.mp hxT
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiffAB.mpr ⟨h1, hBx⟩) h2
      · exact absurd (hiffAB.mp h2).1 h1
      · rfl
    · rw [Set.indicator_of_notMem hxT]
      have hnotB : ¬ ∀ j : Fin kB, (B j).eval x = 0 := mt hiffB.mpr hxT
      have hnotAB : ¬ ∀ j : Fin (kA + kB), (Fin.append A B j).eval x = 0 :=
        fun h ↦ hnotB (hiffAB.mp h).2
      rw [ite_eq_right hnotAB]

/-- **Lemma 2.15** (, `EO^𝒜` superset form). -/
theorem exists_superset_isClassA_of_isEOClassA {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ}
    (hf : IsEOClassA f) {T : Set (Fin (2 * d) → ZMod 2)}
    (hTaff : IsAffineSet T) (hTsub : T ⊆ Function.support f) :
    ∃ T' : Set (Fin (2 * d) → ZMod 2), T ⊆ T' ∧ T' ⊆ Function.support f ∧
      IsClassA (Set.indicator T' f) :=
  ⟨T, Set.Subset.rfl, hTsub, isClassA_restrict_of_isEOClassA hf hTaff hTsub⟩

/-! ### 3. Counterexample for `EO^𝒫` Direct Restriction (Remark 2.16) -/

/-- Unary weight `u(0) = 1`, `u(1) = 3` from Remark 2.16. -/
def remark216Unary (b : ZMod 2) : ℂ :=
  if b = 0 then 1 else 3

/-- The 6-variable signature
`f(x_1, y_1, x_2, y_2, x_3, y_3) = ∏_{i=1}^3 u(x_i) ∏_{i=1}^3 ≠_2(x_i, y_i)` from Remark 2.16
(indexing `(x_1, y_1, x_2, y_2, x_3, y_3)` as `0, 1, 2, 3, 4, 5`). -/
def remark216Sig (x : Fin (2 * 3) → ZMod 2) : ℂ :=
  remark216Unary (x 0) * remark216Unary (x 2) * remark216Unary (x 4) *
    neq2 (x 0) (x 1) * neq2 (x 2) (x 3) * neq2 (x 4) (x 5)

/-- The affine subspace
`T = {x | x_1 ⊕ y_1 = 1, x_2 ⊕ y_2 = 1, x_3 ⊕ y_3 = 1, x_1 ⊕ x_2 ⊕ x_3 = 1}`
from Remark 2.16. -/
def remark216Subspace : Set (Fin (2 * 3) → ZMod 2) :=
  {x | x 0 ≠ x 1 ∧ x 2 ≠ x 3 ∧ x 4 ≠ x 5 ∧ x 0 + x 2 + x 4 = 1}

/-- Every signature in `𝒫` remains in `𝒫` after intersecting with `{0, 1}^M`. -/
theorem IsClassP.indicator_pairingSet {d : ℕ} {f : (Fin (2 * d) → ZMod 2) → ℂ}
    (hf : IsClassP f) (M : PerfectPairing d) :
    IsClassP (Set.indicator (pairingSet M) f) := by
  classical
  obtain ⟨factors, hfactors⟩ := isClassP_iff.mp hf
  let pairFactors : List (PFactor (2 * d)) :=
    (List.finRange (2 * d)).map fun i ↦ PFactor.neq i (M.mate i)
  rw [isClassP_iff]
  refine ⟨factors ++ pairFactors, fun x ↦ ?_⟩
  rw [List.map_append, List.prod_append, ← hfactors x]
  have hprod :
      (pairFactors.map fun g ↦ g.eval x).prod = if x ∈ pairingSet M then 1 else 0 := by
    by_cases hx : x ∈ pairingSet M
    · rw [ite_eq_left hx]
      refine List.prod_eq_one fun z hz ↦ ?_
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      rw [PFactor.eval_neq, neq2_eq_ite]
      exact ite_eq_left (Ne.symm (mem_pairingSet_iff.mp hx i))
    · rw [ite_eq_right hx]
      rw [mem_pairingSet_iff] at hx
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      refine List.prod_eq_zero ?_
      refine List.mem_map.mpr ⟨PFactor.neq i (M.mate i),
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
      rw [PFactor.eval_neq, neq2_eq_ite, ite_eq_right (not_not.mpr hi.symm)]
  rw [hprod]
  by_cases hx : x ∈ pairingSet M
  · rw [Set.indicator_of_mem hx, ite_eq_left hx, mul_one]
  · rw [Set.indicator_of_notMem hx, ite_eq_right hx, mul_zero]

/-- **Remark 2.16**: `remark216Sig` lies in `𝒫`. -/
theorem remark216Sig_isClassP : IsClassP remark216Sig := by
  rw [isClassP_iff]
  refine ⟨[PFactor.unary 0 remark216Unary, PFactor.unary 2 remark216Unary,
    PFactor.unary 4 remark216Unary, PFactor.neq 0 1, PFactor.neq 2 3, PFactor.neq 4 5],
    fun x ↦ ?_⟩
  simp [remark216Sig, mul_assoc]

/-- **Remark 2.16**: `remark216Sig` is an EO signature of arity `6` and lies in `EO^𝒫`. -/
theorem remark216Sig_isEOClassP : IsEOClassP remark216Sig := by
  rw [isEOClassP_iff]
  refine ⟨?_, fun M ↦ remark216Sig_isClassP.indicator_pairingSet M⟩
  rw [isEOSignature_iff]
  intro x hx
  rw [Function.mem_support, remark216Sig] at hx
  have h01 : x 0 ≠ x 1 := by
    intro h; apply hx; simp [neq2_eq_ite, h]
  have h23 : x 2 ≠ x 3 := by
    intro h; apply hx; simp [neq2_eq_ite, h]
  have h45 : x 4 ≠ x 5 := by
    intro h; apply hx; simp [neq2_eq_ite, h]
  have hpair : ∀ a b : ZMod 2, a ≠ b → a.val + b.val = 1 := fun a b hab ↦ by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl
    · exact absurd rfl hab
    · decide
    · decide
    · exact absurd rfl hab
  rw [mem_hwEq_iff, hammingWeight_eq_sum_val, Fin.sum_univ_six]
  have hp1 := hpair (x 0) (x 1) h01
  have hp2 := hpair (x 2) (x 3) h23
  have hp3 := hpair (x 4) (x 5) h45
  omega

/-- **Remark 2.16**: `remark216Subspace` is an affine linear subspace contained in `S(f)`. -/
theorem remark216Subspace_isAffine : IsAffineSet remark216Subspace := by
  rw [isAffineSet_iff_xor3_closed]
  intro α hα β hβ γ hγ
  rcases hα with ⟨hα01, hα23, hα45, hαsum⟩
  rcases hβ with ⟨hβ01, hβ23, hβ45, hβsum⟩
  rcases hγ with ⟨hγ01, hγ23, hγ45, hγsum⟩
  have hneq3 : ∀ a₁ b₁ a₂ b₂ a₃ b₃ : ZMod 2,
      a₁ ≠ b₁ → a₂ ≠ b₂ → a₃ ≠ b₃ → a₁ + a₂ + a₃ ≠ b₁ + b₂ + b₃ := by
    intro a₁ b₁ a₂ b₂ a₃ b₃ h1 h2 h3
    rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₂ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₃ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₃ with rfl | rfl <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | decide
  refine ⟨hneq3 _ _ _ _ _ _ hα01 hβ01 hγ01,
    hneq3 _ _ _ _ _ _ hα23 hβ23 hγ23,
    hneq3 _ _ _ _ _ _ hα45 hβ45 hγ45, ?_⟩
  simp only [Pi.add_apply]
  calc
    (α 0 + β 0 + γ 0) + (α 2 + β 2 + γ 2) + (α 4 + β 4 + γ 4)
      = (α 0 + α 2 + α 4) + (β 0 + β 2 + β 4) + (γ 0 + γ 2 + γ 4) := by ring
    _ = 1 + 1 + 1 := by rw [hαsum, hβsum, hγsum]
    _ = 1 := by decide

theorem remark216Subspace_subset_support :
    remark216Subspace ⊆ Function.support remark216Sig := by
  intro x ⟨h01, h23, h45, _⟩
  rw [Function.mem_support, remark216Sig]
  have hu : ∀ b : ZMod 2, remark216Unary b ≠ 0 := fun b ↦ by
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [remark216Unary]
  simp only [neq2_eq_ite, ite_eq_left h01, ite_eq_left h23, ite_eq_left h45, mul_one]
  exact mul_ne_zero (mul_ne_zero (hu _) (hu _)) (hu _)

/-- **Remark 2.16**: restricting `remark216Sig` to the affine subspace `remark216Subspace`
produces a signature outside `𝒫`. -/
theorem not_isClassP_restrict_remark216Sig :
    ¬ IsClassP (Set.indicator remark216Subspace remark216Sig) := by
  rw [isClassP_iff]
  rintro ⟨factors, hfactors⟩
  let v₀ : Fin (2 * 3) → ZMod 2 := ![1, 0, 0, 1, 0, 1]
  let v₁ : Fin (2 * 3) → ZMod 2 := ![0, 1, 1, 0, 0, 1]
  let v₂ : Fin (2 * 3) → ZMod 2 := ![0, 1, 0, 1, 1, 0]
  let w : Fin (2 * 3) → ZMod 2 := ![0, 1, 0, 1, 0, 1]
  have hv₀ : v₀ ∈ remark216Subspace := by
    refine ⟨by decide, by decide, by decide, by decide⟩
  have hv₁ : v₁ ∈ remark216Subspace := by
    refine ⟨by decide, by decide, by decide, by decide⟩
  have hv₂ : v₂ ∈ remark216Subspace := by
    refine ⟨by decide, by decide, by decide, by decide⟩
  have hw_not : w ∉ remark216Subspace := by
    rintro ⟨_, _, _, hsum⟩
    have h0 : w 0 + w 2 + w 4 = 0 := by decide
    rw [h0] at hsum
    exact zero_ne_one hsum
  have hpair_agree : ∀ i j : Fin (2 * 3),
      (w i = v₀ i ∧ w j = v₀ j) ∨ (w i = v₁ i ∧ w j = v₁ j) ∨ (w i = v₂ i ∧ w j = v₂ j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hval_ne : ∀ v ∈ remark216Subspace, (factors.map fun g ↦ g.eval v).prod ≠ 0 := by
    intro v hv
    rw [← hfactors v, Set.indicator_of_mem hv]
    exact remark216Subspace_subset_support hv
  have hfactor_ne : ∀ g ∈ factors, g.eval w ≠ 0 := by
    intro g hg
    have hg0 : g.eval v₀ ≠ 0 := fun h0 ↦
      hval_ne v₀ hv₀ (List.prod_eq_zero (List.mem_map.mpr ⟨g, hg, h0⟩))
    have hg1 : g.eval v₁ ≠ 0 := fun h0 ↦
      hval_ne v₁ hv₁ (List.prod_eq_zero (List.mem_map.mpr ⟨g, hg, h0⟩))
    have hg2 : g.eval v₂ ≠ 0 := fun h0 ↦
      hval_ne v₂ hv₂ (List.prod_eq_zero (List.mem_map.mpr ⟨g, hg, h0⟩))
    cases g with
    | const c => simpa using hg0
    | unary i u =>
      rcases hpair_agree i i with ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩
      · simpa [hi] using hg0
      · simpa [hi] using hg1
      · simpa [hi] using hg2
    | eq i j =>
      rcases hpair_agree i j with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · simpa [hi, hj] using hg0
      · simpa [hi, hj] using hg1
      · simpa [hi, hj] using hg2
    | neq i j =>
      rcases hpair_agree i j with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · simpa [hi, hj] using hg0
      · simpa [hi, hj] using hg1
      · simpa [hi, hj] using hg2
  have hw_zero : (factors.map fun g ↦ g.eval w).prod = 0 := by
    rw [← hfactors w, Set.indicator_of_notMem hw_not]
  obtain ⟨g, hg, hg0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hw_zero)
  exact hfactor_ne g hg hg0

end Papers.arxiv_2607_27961
