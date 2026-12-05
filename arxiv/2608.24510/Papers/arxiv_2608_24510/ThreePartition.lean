module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24510.ThreePartitionSetup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Strong (Unary) NP-Hardness of 3-Partition: Backward Direction and Main Theorem

This module completes the correctness proof of `toThreePartition` (`mem_of_toThreePartition`,
`toThreePartition_mem_iff`) and deduces strong (unary) NP-hardness of `ThreePartition`
(`threePartition_unary_npHard`) from `Cslib.Complexity.ThreeExactCover_npHard` under standard
Lean axioms.

## Main results

* `Papers.arxiv_2608_24510.mem_of_toThreePartition`: backward correctness direction.
* `Papers.arxiv_2608_24510.toThreePartition_mem_iff`: full reduction equivalence.
* `Papers.arxiv_2608_24510.threePartition_unary_npHard`: `ThreePartition` under
  `encUnaryThreePartition` is NP-hard.
-/

public section

namespace Papers.arxiv_2608_24510

open Cslib.Complexity Turing.MultiTapeTM

private inductive CanonTriple (m : ℕ) : Type
  | t0In (k : Fin m)
  | t0Out (k : Fin m)
  | t1In (k : Fin m)
  | t1Out (k : Fin m)
  | t2In (k : Fin m)
  | t2Out (k : Fin m)
  | t3In (k : Fin m)
  | t3Out (k : Fin m)
  | t4In (k : Fin m)
  | t4Out (k : Fin m)
  deriving DecidableEq

private theorem perm_three_cases {p q r u v w : ℕ} (h : ([p, q, r] : List ℕ).Perm [u, v, w]) :
    (p = u ∧ q = v ∧ r = w) ∨ (p = u ∧ r = v ∧ q = w) ∨
    (q = u ∧ p = v ∧ r = w) ∨ (q = u ∧ r = v ∧ p = w) ∨
    (r = u ∧ p = v ∧ q = w) ∨ (r = u ∧ q = v ∧ p = w) := by
  have hm1 : u ∈ ([p, q, r] : List ℕ) := h.symm.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1
  rcases hm1 with hu | hu | hu
  · subst u
    have h' := List.Perm.cons_inv h
    have hm2 : v ∈ ([q, r] : List ℕ) := h'.symm.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
    rcases hm2 with hv | hv
    · subst v; have : r = w := by simpa using List.Perm.cons_inv h'
      exact Or.inl ⟨rfl, rfl, this⟩
    · subst v; have h'' : ([q, r] : List ℕ).Perm [r, q] := List.Perm.swap _ _ _
      have : q = w := by simpa using List.Perm.cons_inv (h''.symm.trans h')
      exact Or.inr (Or.inl ⟨rfl, rfl, this⟩)
  · subst u
    have h1 : ([p, q, r] : List ℕ).Perm [q, p, r] := List.Perm.swap _ _ _
    have h' := List.Perm.cons_inv (h1.symm.trans h)
    have hm2 : v ∈ ([p, r] : List ℕ) := h'.symm.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
    rcases hm2 with hv | hv
    · subst v; have : r = w := by simpa using List.Perm.cons_inv h'
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, this⟩))
    · subst v; have h2 : ([p, r] : List ℕ).Perm [r, p] := List.Perm.swap _ _ _
      have : p = w := by simpa using List.Perm.cons_inv (h2.symm.trans h')
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, this⟩)))
  · subst u
    have h1 : ([p, q, r] : List ℕ).Perm [r, p, q] :=
      (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
    have h' := List.Perm.cons_inv (h1.symm.trans h)
    have hm2 : v ∈ ([p, q] : List ℕ) := h'.symm.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
    rcases hm2 with hv | hv
    · subst v; have : q = w := by simpa using List.Perm.cons_inv h'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, this⟩))))
    · subst v; have h2 : ([p, q] : List ℕ).Perm [q, p] := List.Perm.swap _ _ _
      have : p = w := by simpa using List.Perm.cons_inv (h2.symm.trans h')
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, this⟩))))

private theorem nat_sum_sq_eq {a b c : ℕ} (hlin : a + b = 2 * c)
    (hsq : a * a + b * b = 2 * (c * c)) : a = c ∧ b = c := by
  have h1 : (a : ℤ) + b = 2 * c := by exact_mod_cast hlin
  have h2 : (a : ℤ) * a + b * b = 2 * (c * c) := by exact_mod_cast hsq
  have hdiff : ((a : ℤ) - b) ^ 2 = 0 := by nlinarith
  have hab : (a : ℤ) = b := by nlinarith
  omega

/-! ### Module-level item constructors for `toThreePartition` -/

private abbrev tpU (C : List (List ℕ)) : ℕ := (univList C).length
private abbrev tpM (C : List (List ℕ)) : ℕ := C.length
private abbrev tpR0 (C : List (List ℕ)) : ℕ := 3 * tpU C + 1
private abbrev tpR1 (C : List (List ℕ)) : ℕ := 6 * tpM C + 1
private abbrev tpR2 (C : List (List ℕ)) : ℕ := 6 * tpM C * tpM C + 1

private abbrev tpAOf (C : List (List ℕ)) (S : List ℕ) : ℕ := rankOf (univList C) (S.headD 0)
private abbrev tpBOf (C : List (List ℕ)) (S : List ℕ) : ℕ := rankOf (univList C) (S.tail.headD 0)
private abbrev tpCOf (C : List (List ℕ)) (S : List ℕ) : ℕ :=
  rankOf (univList C) (S.tail.tail.headD 0)

private abbrev tpE_real (C : List (List ℕ)) (u : ℕ) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) u 0 0 1 27
private abbrev tpE_dum (C : List (List ℕ)) (u : ℕ) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) u 0 0 2 27
private abbrev tpL0 (C : List (List ℕ)) (k a : ℕ) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) (tpU C - a) (2 * tpM C - k) (2 * tpM C * tpM C - k * k) 2 45
private abbrev tpL1 (C : List (List ℕ)) (k b : ℕ) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) (tpU C - b) (2 * tpM C - k) (2 * tpM C * tpM C - k * k) 2 33
private abbrev tpL2 (C : List (List ℕ)) (k c : ℕ) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) (tpU C - c) (2 * tpM C - 2 * k)
    (2 * tpM C * tpM C - 2 * k * k) 2 42
private abbrev tpS0_hi (C : List (List ℕ)) (k : ℕ) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) 0 k (k * k) 2 28
private abbrev tpS0_lo (C : List (List ℕ)) (k : ℕ) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) 0 k (k * k) 1 28
private abbrev tpS1_hi (C : List (List ℕ)) (k : ℕ) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) 0 k (k * k) 2 40
private abbrev tpS1_lo (C : List (List ℕ)) (k : ℕ) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) 0 k (k * k) 1 40
private abbrev tpS2_hi (C : List (List ℕ)) (k : ℕ) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) 0 (2 * k) (2 * k * k) 2 31
private abbrev tpS2_lo (C : List (List ℕ)) (k : ℕ) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) 0 (2 * k) (2 * k * k) 1 31
private abbrev tpM_hi (C : List (List ℕ)) (k : ℕ) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) (tpU C) (2 * tpM C - 2 * k) (2 * tpM C * tpM C - 2 * k * k) 3 32
private abbrev tpM_lo (C : List (List ℕ)) (k : ℕ) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) (tpU C) (2 * tpM C - 2 * k) (2 * tpM C * tpM C - 2 * k * k) 1 32
private abbrev tpG_in (C : List (List ℕ)) : ℕ := mrEnc (tpR0 C) (tpR1 C) (tpR2 C) 0 0 0 3 37
private abbrev tpG_out (C : List (List ℕ)) : ℕ := mrEnc (tpR0 C) (tpR1 C) (tpR2 C) 0 0 0 0 37
private abbrev tpB (C : List (List ℕ)) : ℕ :=
  mrEnc (tpR0 C) (tpR1 C) (tpR2 C) (tpU C) (2 * tpM C) (2 * tpM C * tpM C) 5 100

private def tpEItems (C : List (List ℕ)) : List ℕ :=
  (univList C).zipIdx.flatMap fun p ↦
    tpE_real C p.2 ::
      List.replicate ((C.filter fun S ↦ decide (p.1 ∈ S)).length - 1) (tpE_dum C p.2)

private def tpKItems (C : List (List ℕ)) : List ℕ :=
  C.zipIdx.flatMap fun sk ↦
    [ tpL0 C sk.2 (tpAOf C sk.1), tpL1 C sk.2 (tpBOf C sk.1), tpL2 C sk.2 (tpCOf C sk.1),
      tpS0_hi C sk.2, tpS0_lo C sk.2, tpS1_hi C sk.2, tpS1_lo C sk.2,
      tpS2_hi C sk.2, tpS2_lo C sk.2, tpM_hi C sk.2, tpM_lo C sk.2 ]

private def tpGItems (C : List (List ℕ)) : List ℕ :=
  List.replicate (tpU C / 3) (tpG_in C) ++ List.replicate (tpM C - tpU C / 3) (tpG_out C)

private def tpItems (C : List (List ℕ)) : List ℕ :=
  tpEItems C ++ tpKItems C ++ tpGItems C

private def tpCanonList (C : List (List ℕ)) : CanonTriple (tpM C) → List ℕ
  | .t0In k => [tpE_real C (tpAOf C (C[k.val]'k.isLt)),
      tpL0 C k.val (tpAOf C (C[k.val]'k.isLt)), tpS0_hi C k.val]
  | .t0Out k => [tpE_dum C (tpAOf C (C[k.val]'k.isLt)),
      tpL0 C k.val (tpAOf C (C[k.val]'k.isLt)), tpS0_lo C k.val]
  | .t1In k => [tpE_real C (tpBOf C (C[k.val]'k.isLt)),
      tpL1 C k.val (tpBOf C (C[k.val]'k.isLt)), tpS1_hi C k.val]
  | .t1Out k => [tpE_dum C (tpBOf C (C[k.val]'k.isLt)),
      tpL1 C k.val (tpBOf C (C[k.val]'k.isLt)), tpS1_lo C k.val]
  | .t2In k => [tpE_real C (tpCOf C (C[k.val]'k.isLt)),
      tpL2 C k.val (tpCOf C (C[k.val]'k.isLt)), tpS2_hi C k.val]
  | .t2Out k => [tpE_dum C (tpCOf C (C[k.val]'k.isLt)),
      tpL2 C k.val (tpCOf C (C[k.val]'k.isLt)), tpS2_lo C k.val]
  | .t3In k => [tpS0_lo C k.val, tpS1_lo C k.val, tpM_hi C k.val]
  | .t3Out k => [tpS0_hi C k.val, tpS1_hi C k.val, tpM_lo C k.val]
  | .t4In k => [tpS2_lo C k.val, tpM_lo C k.val, tpG_in C]
  | .t4Out k => [tpS2_hi C k.val, tpM_hi C k.val, tpG_out C]

/-! ### Shared arithmetic and rank helpers -/

private theorem tp_sq_le {m k : ℕ} (hk : k < m) :
    k * k ≤ 2 * m * m ∧ 2 * k * k ≤ 2 * m * m := by
  have h1 : k * k ≤ m * m := Nat.mul_le_mul (le_of_lt hk) (le_of_lt hk)
  have h2 : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
  have h3 : 2 * m * m = 2 * (m * m) := Nat.mul_assoc 2 m m
  omega

private theorem tp_mr_eq_iff {C : List (List ℕ)}
    {a0 a1 a2 a3 atag b0 b1 b2 b3 btag : ℕ}
    (ha0 : a0 ≤ tpU C) (ha1 : a1 ≤ 2 * tpM C) (ha2 : a2 ≤ 2 * tpM C * tpM C) (ha3 : a3 ≤ 3)
    (hb0 : b0 ≤ tpU C) (hb1 : b1 ≤ 2 * tpM C) (hb2 : b2 ≤ 2 * tpM C * tpM C) (hb3 : b3 ≤ 3) :
    mrEnc (tpR0 C) (tpR1 C) (tpR2 C) a0 a1 a2 a3 atag =
        mrEnc (tpR0 C) (tpR1 C) (tpR2 C) b0 b1 b2 b3 btag ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ atag = btag := by
  have hR0 : tpR0 C = 3 * tpU C + 1 := rfl
  have hR1 : tpR1 C = 6 * tpM C + 1 := rfl
  have hR2 : tpR2 C = 6 * tpM C * tpM C + 1 := rfl
  have h1 : 2 * tpM C * tpM C = 2 * (tpM C * tpM C) := Nat.mul_assoc 2 _ _
  have h2 : 6 * tpM C * tpM C = 6 * (tpM C * tpM C) := Nat.mul_assoc 6 _ _
  refine ⟨fun h ↦ mrEnc_inj (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) h, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem tp_mr_ne {C : List (List ℕ)}
    {a0 a1 a2 a3 atag b0 b1 b2 b3 btag : ℕ}
    (ha0 : a0 ≤ tpU C) (ha1 : a1 ≤ 2 * tpM C) (ha2 : a2 ≤ 2 * tpM C * tpM C) (ha3 : a3 ≤ 3)
    (hb0 : b0 ≤ tpU C) (hb1 : b1 ≤ 2 * tpM C) (hb2 : b2 ≤ 2 * tpM C * tpM C) (hb3 : b3 ≤ 3)
    (hor : a3 ≠ b3 ∨ atag ≠ btag) :
    mrEnc (tpR0 C) (tpR1 C) (tpR2 C) a0 a1 a2 a3 atag ≠
      mrEnc (tpR0 C) (tpR1 C) (tpR2 C) b0 b1 b2 b3 btag := fun h ↦ by
  have := (tp_mr_eq_iff ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3).mp h; omega

private theorem tp_ranks {C : List (List ℕ)} (htrip : ∀ S ∈ C, S.length = 3 ∧ S.Nodup) :
    ∀ S ∈ C,
      tpAOf C S < tpU C ∧ tpBOf C S < tpU C ∧ tpCOf C S < tpU C ∧
      tpAOf C S ≠ tpBOf C S ∧ tpAOf C S ≠ tpCOf C S ∧ tpBOf C S ≠ tpCOf C S ∧
      ∀ u : Fin (tpU C), ((univList C)[u.val]'u.isLt ∈ S ↔
        u.val = tpAOf C S ∨ u.val = tpBOf C S ∨ u.val = tpCOf C S) := by
  intro S hS
  obtain ⟨hSeq, hab, hac, hbc⟩ := triple_elems (htrip S hS)
  have hma : S.headD 0 ∈ univList C :=
    mem_univList.mpr (List.mem_flatten.mpr ⟨S, hS, by rw [hSeq]; simp⟩)
  have hmb : S.tail.headD 0 ∈ univList C :=
    mem_univList.mpr (List.mem_flatten.mpr ⟨S, hS, by rw [hSeq]; simp⟩)
  have hmc : S.tail.tail.headD 0 ∈ univList C :=
    mem_univList.mpr (List.mem_flatten.mpr ⟨S, hS, by rw [hSeq]; simp⟩)
  obtain ⟨ha1, ha2⟩ := rankOf_spec hma
  obtain ⟨hb1, hb2⟩ := rankOf_spec hmb
  obtain ⟨hc1, hc2⟩ := rankOf_spec hmc
  refine ⟨ha1, hb1, hc1,
    fun h ↦ hab (rankOf_inj hma hmb h),
    fun h ↦ hac (rankOf_inj hma hmc h),
    fun h ↦ hbc (rankOf_inj hmb hmc h), fun u ↦ ?_⟩
  have hmemS : (univList C)[u.val]'u.isLt ∈ S ↔
      (univList C)[u.val]'u.isLt = S.headD 0 ∨
      (univList C)[u.val]'u.isLt = S.tail.headD 0 ∨
      (univList C)[u.val]'u.isLt = S.tail.tail.headD 0 := by
    conv_lhs => rw [hSeq]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [hmemS]
  constructor
  · rintro (h | h | h)
    · left; dsimp only [tpAOf]; rw [← h, rankOf_getElem (univList_nodup C) u.isLt]
    · right; left; dsimp only [tpBOf]; rw [← h, rankOf_getElem (univList_nodup C) u.isLt]
    · right; right; dsimp only [tpCOf]; rw [← h, rankOf_getElem (univList_nodup C) u.isLt]
  · rintro (h | h | h)
    · left; rw [← ha2]; simp only [h]
    · right; left; rw [← hb2]; simp only [h]
    · right; right; rw [← hc2]; simp only [h]

private theorem tp_item_mem {C : List (List ℕ)} : ∀ v ∈ tpItems C,
    (∃ u : Fin (tpU C), v = tpE_real C u.val ∨ v = tpE_dum C u.val) ∨
    (∃ k : Fin (tpM C),
      v = tpL0 C k.val (tpAOf C (C[k.val]'k.isLt)) ∨
      v = tpL1 C k.val (tpBOf C (C[k.val]'k.isLt)) ∨
      v = tpL2 C k.val (tpCOf C (C[k.val]'k.isLt)) ∨
      v = tpS0_hi C k.val ∨ v = tpS0_lo C k.val ∨
      v = tpS1_hi C k.val ∨ v = tpS1_lo C k.val ∨
      v = tpS2_hi C k.val ∨ v = tpS2_lo C k.val ∨
      v = tpM_hi C k.val ∨ v = tpM_lo C k.val) ∨
    (v = tpG_in C ∨ v = tpG_out C) := by
  have hU_eq : tpU C = (univList C).length := rfl
  have hM_eq : tpM C = C.length := rfl
  intro v hv
  simp only [tpItems, List.mem_append] at hv
  rcases hv with (he | hk) | hg
  · left
    simp only [tpEItems, List.mem_flatMap] at he
    rcases he with ⟨p, hp, hv'⟩
    have hzip := (List.mem_zipIdx_iff_getElem? (l := univList C)).mp hp
    have hp2 : p.2 < tpU C := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hzip; simp at hzip
    simp only [List.mem_cons, List.mem_replicate] at hv'
    rcases hv' with rfl | ⟨_, rfl⟩
    · exact ⟨⟨p.2, hp2⟩, Or.inl rfl⟩
    · exact ⟨⟨p.2, hp2⟩, Or.inr rfl⟩
  · right; left
    simp only [tpKItems, List.mem_flatMap] at hk
    rcases hk with ⟨sk, hsk, hv'⟩
    have hzip := (List.mem_zipIdx_iff_getElem? (l := C)).mp hsk
    have hk2 : sk.2 < tpM C := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hzip; simp at hzip
    have hsk1 : C[sk.2]'hk2 = sk.1 := by
      rw [List.getElem?_eq_getElem hk2, Option.some.injEq] at hzip; exact hzip
    refine ⟨⟨sk.2, hk2⟩, ?_⟩
    rw [hsk1]
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hv'
  · right; right
    simp only [tpGItems, List.mem_append, List.mem_replicate] at hg
    rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem tp_classify_triples {C : List (List ℕ)}
    (htrip : ∀ S ∈ C, S.length = 3 ∧ S.Nodup)
    {ts : List (ℕ × ℕ × ℕ)} (hperm : (tpItems C).Perm (flattenTriples ts))
    (hsum : ∀ t ∈ ts, t.1 + t.2.1 + t.2.2 = tpB C) :
    ∀ t ∈ ts, ∃ c : CanonTriple (tpM C),
      ([t.1, t.2.1, t.2.2] : List ℕ).Perm (tpCanonList C c) := by
  have hranks := tp_ranks htrip
  have hR0 : tpR0 C = 3 * tpU C + 1 := rfl
  have hR1 : tpR1 C = 6 * tpM C + 1 := rfl
  have hR2 : tpR2 C = 6 * tpM C * tpM C + 1 := rfl
  have h2m2_lt : 2 * tpM C * tpM C < tpR2 C := by
    have h1 : 2 * tpM C * tpM C = 2 * (tpM C * tpM C) := Nat.mul_assoc 2 _ _
    have h2 : 6 * tpM C * tpM C = 6 * (tpM C * tpM C) := Nat.mul_assoc 6 _ _
    omega
  have h6m2_lt : 3 * (2 * tpM C * tpM C) < tpR2 C := by
    have h1 : 2 * tpM C * tpM C = 2 * (tpM C * tpM C) := Nat.mul_assoc 2 _ _
    have h2 : 6 * tpM C * tpM C = 6 * (tpM C * tpM C) := Nat.mul_assoc 6 _ _
    omega
  have hitem_digits : ∀ v ∈ tpItems C,
      ∃ d0 d1 d2 d3 tag, v = mrEnc (tpR0 C) (tpR1 C) (tpR2 C) d0 d1 d2 d3 tag ∧
        d0 ≤ tpU C ∧ d1 ≤ 2 * tpM C ∧ d2 ≤ 2 * tpM C * tpM C ∧ d3 ≤ 3 ∧ tag ∈ tagList := by
    intro v hv
    rcases tp_item_mem v hv with ⟨u, rfl | rfl⟩ | ⟨k, h⟩ | (rfl | rfl)
    · exact ⟨u.val, 0, 0, 1, 27, rfl, by omega, by omega, by omega, by omega,
        by simp [mem_tagList_iff]⟩
    · exact ⟨u.val, 0, 0, 2, 27, rfl, by omega, by omega, by omega, by omega,
        by simp [mem_tagList_iff]⟩
    · have hk2 := tp_sq_le k.isLt
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, _, _, 2, 45, rfl, by omega, by omega, by omega, by omega,
          by simp [mem_tagList_iff]⟩
      · exact ⟨_, _, _, 2, 33, rfl, by omega, by omega, by omega, by omega,
          by simp [mem_tagList_iff]⟩
      · exact ⟨_, _, _, 2, 42, rfl, by omega, by omega, by omega, by omega,
          by simp [mem_tagList_iff]⟩
      · exact ⟨0, k.val, k.val * k.val, 2, 28, rfl, by omega, by omega, hk2.1,
          by omega, by simp [mem_tagList_iff]⟩
      · exact ⟨0, k.val, k.val * k.val, 1, 28, rfl, by omega, by omega, hk2.1,
          by omega, by simp [mem_tagList_iff]⟩
      · exact ⟨0, k.val, k.val * k.val, 2, 40, rfl, by omega, by omega, hk2.1,
          by omega, by simp [mem_tagList_iff]⟩
      · exact ⟨0, k.val, k.val * k.val, 1, 40, rfl, by omega, by omega, hk2.1,
          by omega, by simp [mem_tagList_iff]⟩
      · exact ⟨0, 2 * k.val, 2 * k.val * k.val, 2, 31, rfl, by omega, by omega, hk2.2,
          by omega, by simp [mem_tagList_iff]⟩
      · exact ⟨0, 2 * k.val, 2 * k.val * k.val, 1, 31, rfl, by omega, by omega, hk2.2,
          by omega, by simp [mem_tagList_iff]⟩
      · exact ⟨tpU C, _, _, 3, 32, rfl, by omega, by omega, by omega, by omega,
          by simp [mem_tagList_iff]⟩
      · exact ⟨tpU C, _, _, 1, 32, rfl, by omega, by omega, by omega, by omega,
          by simp [mem_tagList_iff]⟩
    · exact ⟨0, 0, 0, 3, 37, rfl, by omega, by omega, by omega, by omega, by simp [mem_tagList_iff]⟩
    · exact ⟨0, 0, 0, 0, 37, rfl, by omega, by omega, by omega, by omega, by simp [mem_tagList_iff]⟩
  have hpin_by_tag : ∀ v ∈ tpItems C,
      (mrTag (tpR0 C) (tpR1 C) (tpR2 C) v = 27 →
        ∃ u : Fin (tpU C), v = tpE_real C u.val ∨ v = tpE_dum C u.val) ∧
      (mrTag (tpR0 C) (tpR1 C) (tpR2 C) v = 28 →
        ∃ k : Fin (tpM C), v = tpS0_hi C k.val ∨ v = tpS0_lo C k.val) ∧
      (mrTag (tpR0 C) (tpR1 C) (tpR2 C) v = 40 →
        ∃ k : Fin (tpM C), v = tpS1_hi C k.val ∨ v = tpS1_lo C k.val) ∧
      (mrTag (tpR0 C) (tpR1 C) (tpR2 C) v = 31 →
        ∃ k : Fin (tpM C), v = tpS2_hi C k.val ∨ v = tpS2_lo C k.val) ∧
      (mrTag (tpR0 C) (tpR1 C) (tpR2 C) v = 45 →
        ∃ k : Fin (tpM C), v = tpL0 C k.val (tpAOf C (C[k.val]'k.isLt))) ∧
      (mrTag (tpR0 C) (tpR1 C) (tpR2 C) v = 33 →
        ∃ k : Fin (tpM C), v = tpL1 C k.val (tpBOf C (C[k.val]'k.isLt))) ∧
      (mrTag (tpR0 C) (tpR1 C) (tpR2 C) v = 42 →
        ∃ k : Fin (tpM C), v = tpL2 C k.val (tpCOf C (C[k.val]'k.isLt))) ∧
      (mrTag (tpR0 C) (tpR1 C) (tpR2 C) v = 32 →
        ∃ k : Fin (tpM C), v = tpM_hi C k.val ∨ v = tpM_lo C k.val) ∧
      (mrTag (tpR0 C) (tpR1 C) (tpR2 C) v = 37 → v = tpG_in C ∨ v = tpG_out C) := by
    intro v hv
    rcases tp_item_mem v hv with ⟨u, rfl | rfl⟩ | ⟨k, h⟩ | (rfl | rfl)
    · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpE_real C u.val) = 27 :=
        mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
      refine ⟨fun _ ↦ ⟨u, Or.inl rfl⟩, fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by omega, fun h ↦ by omega⟩
    · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpE_dum C u.val) = 27 :=
        mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
      refine ⟨fun _ ↦ ⟨u, Or.inr rfl⟩, fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by omega, fun h ↦ by omega⟩
    · have hk2 := tp_sq_le k.isLt
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpL0 C k.val (tpAOf C (C[k.val]'k.isLt))) =
            45 := mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun _ ↦ ⟨k, rfl⟩, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega⟩
      · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpL1 C k.val (tpBOf C (C[k.val]'k.isLt))) =
            33 := mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega, fun _ ↦ ⟨k, rfl⟩, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega⟩
      · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpL2 C k.val (tpCOf C (C[k.val]'k.isLt))) =
            42 := mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨k, rfl⟩, fun h ↦ by omega,
          fun h ↦ by omega⟩
      · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpS0_hi C k.val) = 28 :=
          mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun h ↦ by omega, fun _ ↦ ⟨k, Or.inl rfl⟩, fun h ↦ by omega,
          fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega, fun h ↦ by omega⟩
      · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpS0_lo C k.val) = 28 :=
          mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun h ↦ by omega, fun _ ↦ ⟨k, Or.inr rfl⟩, fun h ↦ by omega,
          fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega, fun h ↦ by omega⟩
      · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpS1_hi C k.val) = 40 :=
          mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨k, Or.inl rfl⟩,
          fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega, fun h ↦ by omega⟩
      · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpS1_lo C k.val) = 40 :=
          mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨k, Or.inr rfl⟩,
          fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega, fun h ↦ by omega⟩
      · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpS2_hi C k.val) = 31 :=
          mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun _ ↦ ⟨k, Or.inl rfl⟩, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega, fun h ↦ by omega⟩
      · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpS2_lo C k.val) = 31 :=
          mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun _ ↦ ⟨k, Or.inr rfl⟩, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega, fun h ↦ by omega⟩
      · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpM_hi C k.val) = 32 :=
          mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun _ ↦ ⟨k, Or.inl rfl⟩, fun h ↦ by omega⟩
      · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpM_lo C k.val) = 32 :=
          mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
        refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
          fun _ ↦ ⟨k, Or.inr rfl⟩, fun h ↦ by omega⟩
    · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpG_in C) = 37 :=
        mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
      refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
        fun _ ↦ Or.inl rfl⟩
    · have ht : mrTag (tpR0 C) (tpR1 C) (tpR2 C) (tpG_out C) = 37 :=
        mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
      refine ⟨fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
        fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega,
        fun _ ↦ Or.inr rfl⟩
  intro t ht
  have hmem3 : ∀ z ∈ ([t.1, t.2.1, t.2.2] : List ℕ), z ∈ tpItems C := fun z hz ↦
    hperm.symm.subset (List.mem_flatMap.mpr ⟨t, ht, hz⟩)
  obtain ⟨a0, a1, a2, a3, atag, haeq, ha0, ha1, ha2, ha3, hat⟩ :=
    hitem_digits t.1 (hmem3 t.1 (by simp))
  obtain ⟨b0, b1, b2, b3, btag, hbeq, hb0, hb1, hb2, hb3, hbt⟩ :=
    hitem_digits t.2.1 (hmem3 t.2.1 (by simp))
  obtain ⟨c0, c1, c2, c3, ctag, hceq, hc0, hc1, hc2, hc3, hct⟩ :=
    hitem_digits t.2.2 (hmem3 t.2.2 (by simp))
  have hta : mrTag (tpR0 C) (tpR1 C) (tpR2 C) t.1 = atag := by
    rw [haeq]; exact mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
  have htb : mrTag (tpR0 C) (tpR1 C) (tpR2 C) t.2.1 = btag := by
    rw [hbeq]; exact mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
  have htc : mrTag (tpR0 C) (tpR1 C) (tpR2 C) t.2.2 = ctag := by
    rw [hceq]; exact mrTag_mrEnc (by omega) (by omega) (by omega) (by omega)
  have htsum : t.1 + t.2.1 + t.2.2 = tpB C := hsum t ht
  have htsum' := htsum
  rw [haeq, hbeq, hceq, mrEnc_add_three] at htsum'
  have hinj := mrEnc_inj (R₀ := tpR0 C) (R₁ := tpR1 C) (R₂ := tpR2 C)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) htsum'
  have hperm_of_tag : ∀ {t1 t2 t3 : ℕ},
      ([atag, btag, ctag] : List ℕ).Perm [t1, t2, t3] →
      ∃ x y z : ℕ, ([t.1, t.2.1, t.2.2] : List ℕ).Perm [x, y, z] ∧
        x ∈ tpItems C ∧ y ∈ tpItems C ∧ z ∈ tpItems C ∧ x + y + z = tpB C ∧
        mrTag (tpR0 C) (tpR1 C) (tpR2 C) x = t1 ∧
        mrTag (tpR0 C) (tpR1 C) (tpR2 C) y = t2 ∧
        mrTag (tpR0 C) (tpR1 C) (tpR2 C) z = t3 := by
    intro t1 t2 t3 hp
    rcases perm_three_cases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨t.1, t.2.1, t.2.2, List.Perm.refl _, hmem3 _ (by simp), hmem3 _ (by simp),
        hmem3 _ (by simp), htsum, hta, htb, htc⟩
    · exact ⟨t.1, t.2.2, t.2.1, List.Perm.cons _ (List.Perm.swap _ _ _),
        hmem3 _ (by simp), hmem3 _ (by simp), hmem3 _ (by simp), by omega, hta, htc, htb⟩
    · exact ⟨t.2.1, t.1, t.2.2, List.Perm.swap _ _ _,
        hmem3 _ (by simp), hmem3 _ (by simp), hmem3 _ (by simp), by omega, htb, hta, htc⟩
    · exact ⟨t.2.1, t.2.2, t.1,
        (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)),
        hmem3 _ (by simp), hmem3 _ (by simp), hmem3 _ (by simp), by omega, htb, htc, hta⟩
    · exact ⟨t.2.2, t.1, t.2.1,
        (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _),
        hmem3 _ (by simp), hmem3 _ (by simp), hmem3 _ (by simp), by omega, htc, hta, htb⟩
    · exact ⟨t.2.2, t.2.1, t.1,
        (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans
          (List.Perm.swap _ _ _)),
        hmem3 _ (by simp), hmem3 _ (by simp), hmem3 _ (by simp), by omega, htc, htb, hta⟩
  rcases tag_triple_classify hat hbt hct hinj.2.2.2.2 with h0 | h1 | h2 | h3 | h4
  · obtain ⟨x, y, z, hpt, hx, hy, hz, hxyz, htx, hty, htz⟩ := hperm_of_tag h0
    obtain ⟨u, hxu⟩ := (hpin_by_tag x hx).1 htx
    obtain ⟨kS, hyk⟩ := (hpin_by_tag y hy).2.1 hty
    obtain ⟨kL, rfl⟩ := (hpin_by_tag z hz).2.2.2.2.1 htz
    have ha_lt := (hranks _ (List.getElem_mem kL.isLt)).1
    have hkS2 := tp_sq_le kS.isLt
    rcases hxu with rfl | rfl <;> rcases hyk with rfl | rfl
    all_goals
      rw [mrEnc_add_three] at hxyz
      have hi := mrEnc_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hxyz
    · refine ⟨.t0In kL, hpt.trans ?_⟩
      rw [show u.val = tpAOf C (C[kL.val]'kL.isLt) by omega, show kS.val = kL.val by omega]
      exact List.Perm.cons _ (List.Perm.swap _ _ _)
    · omega
    · omega
    · refine ⟨.t0Out kL, hpt.trans ?_⟩
      rw [show u.val = tpAOf C (C[kL.val]'kL.isLt) by omega, show kS.val = kL.val by omega]
      exact List.Perm.cons _ (List.Perm.swap _ _ _)
  · obtain ⟨x, y, z, hpt, hx, hy, hz, hxyz, htx, hty, htz⟩ := hperm_of_tag h1
    obtain ⟨u, hxu⟩ := (hpin_by_tag x hx).1 htx
    obtain ⟨kS, hyk⟩ := (hpin_by_tag y hy).2.2.1 hty
    obtain ⟨kL, rfl⟩ := (hpin_by_tag z hz).2.2.2.2.2.1 htz
    have hb_lt := (hranks _ (List.getElem_mem kL.isLt)).2.1
    have hkS2 := tp_sq_le kS.isLt
    rcases hxu with rfl | rfl <;> rcases hyk with rfl | rfl
    all_goals
      rw [mrEnc_add_three] at hxyz
      have hi := mrEnc_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hxyz
    · refine ⟨.t1In kL, hpt.trans ?_⟩
      rw [show u.val = tpBOf C (C[kL.val]'kL.isLt) by omega, show kS.val = kL.val by omega]
      exact List.Perm.cons _ (List.Perm.swap _ _ _)
    · omega
    · omega
    · refine ⟨.t1Out kL, hpt.trans ?_⟩
      rw [show u.val = tpBOf C (C[kL.val]'kL.isLt) by omega, show kS.val = kL.val by omega]
      exact List.Perm.cons _ (List.Perm.swap _ _ _)
  · obtain ⟨x, y, z, hpt, hx, hy, hz, hxyz, htx, hty, htz⟩ := hperm_of_tag h2
    obtain ⟨u, hxu⟩ := (hpin_by_tag x hx).1 htx
    obtain ⟨kS, hyk⟩ := (hpin_by_tag y hy).2.2.2.1 hty
    obtain ⟨kL, rfl⟩ := (hpin_by_tag z hz).2.2.2.2.2.2.1 htz
    have hc_lt := (hranks _ (List.getElem_mem kL.isLt)).2.2.1
    have hkS2 := tp_sq_le kS.isLt
    rcases hxu with rfl | rfl <;> rcases hyk with rfl | rfl
    all_goals
      rw [mrEnc_add_three] at hxyz
      have hi := mrEnc_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hxyz
    · refine ⟨.t2In kL, hpt.trans ?_⟩
      rw [show u.val = tpCOf C (C[kL.val]'kL.isLt) by omega, show kS.val = kL.val by omega]
      exact List.Perm.cons _ (List.Perm.swap _ _ _)
    · omega
    · omega
    · refine ⟨.t2Out kL, hpt.trans ?_⟩
      rw [show u.val = tpCOf C (C[kL.val]'kL.isLt) by omega, show kS.val = kL.val by omega]
      exact List.Perm.cons _ (List.Perm.swap _ _ _)
  · obtain ⟨x, y, z, hpt, hx, hy, hz, hxyz, htx, hty, htz⟩ := hperm_of_tag h3
    obtain ⟨k0, hxk⟩ := (hpin_by_tag x hx).2.1 htx
    obtain ⟨k1, hyk⟩ := (hpin_by_tag y hy).2.2.1 hty
    obtain ⟨kM, hzk⟩ := (hpin_by_tag z hz).2.2.2.2.2.2.2.1 htz
    have hk02 := tp_sq_le k0.isLt
    have hk12 := tp_sq_le k1.isLt
    have hkM2 := tp_sq_le kM.isLt
    have hkM_assoc : 2 * kM.val * kM.val = 2 * (kM.val * kM.val) := Nat.mul_assoc 2 kM.val kM.val
    rcases hxk with rfl | rfl <;> rcases hyk with rfl | rfl <;> rcases hzk with rfl | rfl
    all_goals
      rw [mrEnc_add_three] at hxyz
      have hi := mrEnc_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hxyz
    · omega
    · obtain ⟨e0, e1⟩ := nat_sum_sq_eq (a := k0.val) (b := k1.val) (c := kM.val)
        (by omega) (by omega)
      exact ⟨.t3Out kM, by rw [e0, e1] at hpt; exact hpt⟩
    · omega
    · omega
    · omega
    · omega
    · obtain ⟨e0, e1⟩ := nat_sum_sq_eq (a := k0.val) (b := k1.val) (c := kM.val)
        (by omega) (by omega)
      exact ⟨.t3In kM, by rw [e0, e1] at hpt; exact hpt⟩
    · omega
  · obtain ⟨x, y, z, hpt, hx, hy, hz, hxyz, htx, hty, htz⟩ := hperm_of_tag h4
    obtain ⟨k2, hxk⟩ := (hpin_by_tag x hx).2.2.2.1 htx
    obtain ⟨kM, hyk⟩ := (hpin_by_tag y hy).2.2.2.2.2.2.2.1 hty
    have hzG := (hpin_by_tag z hz).2.2.2.2.2.2.2.2 htz
    have hk22 := tp_sq_le k2.isLt
    rcases hxk with rfl | rfl <;> rcases hyk with rfl | rfl <;> rcases hzG with rfl | rfl
    all_goals
      rw [mrEnc_add_three] at hxyz
      have hi := mrEnc_inj (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hxyz
    · omega
    · exact ⟨.t4Out kM, by rw [show k2.val = kM.val by omega] at hpt; exact hpt⟩
    · omega
    · omega
    · omega
    · omega
    · exact ⟨.t4In kM, by rw [show k2.val = kM.val by omega] at hpt; exact hpt⟩
    · omega

/-! ### Item multiplicity and synchronization helpers -/

private theorem tp_cnt_e_real {C : List (List ℕ)} (u : Fin (tpU C)) :
    (tpItems C).count (tpE_real C u.val) = 1 := by
  have hM_eq : tpM C = C.length := rfl
  have hke : (tpKItems C).count (tpE_real C u.val) = 0 := by
    rw [List.count_eq_zero]; intro hk
    simp only [tpKItems, List.mem_flatMap] at hk
    rcases hk with ⟨sk, hsk, hv⟩
    have hzip := (List.mem_zipIdx_iff_getElem? (l := C)).mp hsk
    have hk2 : sk.2 < tpM C := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hzip; simp at hzip
    have hk2sq := tp_sq_le hk2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h | h | h | h | h | h | h | h | h
    all_goals
      exact tp_mr_ne (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) h
  have hge : (tpGItems C).count (tpE_real C u.val) = 0 := by
    rw [List.count_eq_zero]; intro hg
    simp only [tpGItems, List.mem_append, List.mem_replicate] at hg
    rcases hg with ⟨_, h⟩ | ⟨_, h⟩
    all_goals
      exact tp_mr_ne (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) h
  have hee : (tpEItems C).count (tpE_real C u.val) = 1 := by
    have hzip_U : (univList C).zipIdx = (List.finRange (tpU C)).map fun w : Fin (tpU C) ↦
        ((univList C)[w.val]'w.isLt, w.val) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    have hflat : ∀ (l : List (Fin (tpU C))),
        (l.flatMap fun w ↦ tpE_real C w.val ::
          List.replicate ((C.filter fun S ↦ decide ((univList C)[w.val]'w.isLt ∈ S)).length - 1)
            (tpE_dum C w.val)).count (tpE_real C u.val) =
        (l.map fun w ↦ if w = u then 1 else 0).sum := by
      intro l; induction l with
      | nil => rfl
      | cons w l ih =>
        simp only [List.flatMap_cons, List.count_append, List.count_cons,
          List.count_replicate, beq_iff_eq, List.map_cons, List.sum_cons, ih]
        have hEd : tpE_dum C w.val ≠ tpE_real C u.val :=
          tp_mr_ne (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
        have hEr : (tpE_real C w.val = tpE_real C u.val) ↔ w = u := by
          rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)]
          exact ⟨fun h ↦ Fin.ext h.1, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
        simp [hEd, hEr]
    have hrew : tpEItems C = (List.finRange (tpU C)).flatMap fun w : Fin (tpU C) ↦
        tpE_real C w.val ::
          List.replicate ((C.filter fun S ↦ decide ((univList C)[w.val]'w.isLt ∈ S)).length - 1)
            (tpE_dum C w.val) := by simp only [tpEItems, hzip_U, List.flatMap_map]
    rw [hrew, hflat, ← Fin.sum_univ_def]; simp
  simp only [tpItems, List.count_append, hee, hke, hge]

private theorem tp_cnt_kitem {C : List (List ℕ)} (k : Fin (tpM C)) (d0 d1 d2 d3 tag : ℕ)
    (hd0 : d0 ≤ tpU C) (hd1 : d1 ≤ 2 * tpM C) (hd2 : d2 ≤ 2 * tpM C * tpM C) (hd3 : d3 ≤ 3)
    (ht27 : tag ≠ 27) (ht37 : tag ≠ 37)
    (hper : ∀ j : Fin (tpM C),
      ([ tpL0 C j.val (tpAOf C (C[j.val]'j.isLt)), tpL1 C j.val (tpBOf C (C[j.val]'j.isLt)),
         tpL2 C j.val (tpCOf C (C[j.val]'j.isLt)),
         tpS0_hi C j.val, tpS0_lo C j.val, tpS1_hi C j.val, tpS1_lo C j.val,
         tpS2_hi C j.val, tpS2_lo C j.val, tpM_hi C j.val, tpM_lo C j.val ] : List ℕ).count
        (mrEnc (tpR0 C) (tpR1 C) (tpR2 C) d0 d1 d2 d3 tag) = if j = k then 1 else 0) :
    (tpItems C).count (mrEnc (tpR0 C) (tpR1 C) (tpR2 C) d0 d1 d2 d3 tag) = 1 := by
  have hU_eq : tpU C = (univList C).length := rfl
  have he0 : (tpEItems C).count (mrEnc (tpR0 C) (tpR1 C) (tpR2 C) d0 d1 d2 d3 tag) = 0 := by
    rw [List.count_eq_zero]; intro he
    simp only [tpEItems, List.mem_flatMap, List.mem_cons, List.mem_replicate] at he
    rcases he with ⟨p, hp, h | ⟨_, h⟩⟩
    all_goals
      have hzip := (List.mem_zipIdx_iff_getElem? (l := univList C)).mp hp
      have hp2 : p.2 < tpU C := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hzip; simp at hzip
      exact tp_mr_ne (by omega) (by omega) (by omega) (by omega)
        hd0 hd1 hd2 hd3 (Or.inr ht27.symm) h.symm
  have hg0 : (tpGItems C).count (mrEnc (tpR0 C) (tpR1 C) (tpR2 C) d0 d1 d2 d3 tag) = 0 := by
    rw [List.count_eq_zero]; intro hg
    simp only [tpGItems, List.mem_append, List.mem_replicate] at hg
    rcases hg with ⟨_, h⟩ | ⟨_, h⟩
    all_goals
      exact tp_mr_ne (by omega) (by omega) (by omega) (by omega)
        hd0 hd1 hd2 hd3 (Or.inr ht37.symm) h.symm
  have hk1 : (tpKItems C).count (mrEnc (tpR0 C) (tpR1 C) (tpR2 C) d0 d1 d2 d3 tag) = 1 := by
    have hzip_fin : C.zipIdx = (List.finRange (tpM C)).map fun j : Fin (tpM C) ↦
        (C[j.val]'j.isLt, j.val) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    have hflat : ∀ (l : List (Fin (tpM C))),
        (l.flatMap fun j ↦
          [ tpL0 C j.val (tpAOf C (C[j.val]'j.isLt)), tpL1 C j.val (tpBOf C (C[j.val]'j.isLt)),
            tpL2 C j.val (tpCOf C (C[j.val]'j.isLt)),
            tpS0_hi C j.val, tpS0_lo C j.val, tpS1_hi C j.val, tpS1_lo C j.val,
            tpS2_hi C j.val, tpS2_lo C j.val, tpM_hi C j.val, tpM_lo C j.val ]).count
          (mrEnc (tpR0 C) (tpR1 C) (tpR2 C) d0 d1 d2 d3 tag) =
        (l.map fun j ↦ if j = k then 1 else 0).sum := by
      intro l; induction l with
      | nil => rfl
      | cons j l ih =>
        simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, hper j, ih]
    have hrew : tpKItems C = (List.finRange (tpM C)).flatMap fun j ↦
        [ tpL0 C j.val (tpAOf C (C[j.val]'j.isLt)), tpL1 C j.val (tpBOf C (C[j.val]'j.isLt)),
          tpL2 C j.val (tpCOf C (C[j.val]'j.isLt)),
          tpS0_hi C j.val, tpS0_lo C j.val, tpS1_hi C j.val, tpS1_lo C j.val,
          tpS2_hi C j.val, tpS2_lo C j.val, tpM_hi C j.val, tpM_lo C j.val ] := by
      simp only [tpKItems, hzip_fin, List.flatMap_map]
    rw [hrew, hflat, ← Fin.sum_univ_def]; simp
  simp only [tpItems, List.count_append, he0, hk1, hg0]

private theorem tp_mr_ne_tag {C : List (List ℕ)}
    {a0 a1 a2 a3 atag b0 b1 b2 b3 btag : ℕ}
    (h : a0 ≤ tpU C ∧ a1 ≤ 2 * tpM C ∧ a2 ≤ 2 * tpM C * tpM C ∧ a3 ≤ 3 ∧
      b0 ≤ tpU C ∧ b1 ≤ 2 * tpM C ∧ b2 ≤ 2 * tpM C * tpM C ∧ b3 ≤ 3 ∧
      (a3 ≠ b3 ∨ atag ≠ btag)) :
    mrEnc (tpR0 C) (tpR1 C) (tpR2 C) a0 a1 a2 a3 atag ≠
      mrEnc (tpR0 C) (tpR1 C) (tpR2 C) b0 b1 b2 b3 btag :=
  tp_mr_ne h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2

private theorem count_three_list (a b c v : ℕ) :
    ([a, b, c] : List ℕ).count v =
      (if a = v then 1 else 0) + (if b = v then 1 else 0) + (if c = v then 1 else 0) := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega

private theorem count_three_zero {a b c v : ℕ} (h1 : a ≠ v) (h2 : b ≠ v) (h3 : c ≠ v) :
    ([a, b, c] : List ℕ).count v = 0 := by
  rw [count_three_list, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

private theorem count_three_first {a b c v : ℕ} (h2 : b ≠ v) (h3 : c ≠ v) :
    ([a, b, c] : List ℕ).count v = if a = v then 1 else 0 := by
  rw [count_three_list, ite_eq_right h2, ite_eq_right h3]; omega

private theorem count_three_second {a b c v : ℕ} (h1 : a ≠ v) (h3 : c ≠ v) :
    ([a, b, c] : List ℕ).count v = if b = v then 1 else 0 := by
  rw [count_three_list, ite_eq_right h1, ite_eq_right h3]; omega

private theorem count_three_third {a b c v : ℕ} (h1 : a ≠ v) (h2 : b ≠ v) :
    ([a, b, c] : List ℕ).count v = if c = v then 1 else 0 := by
  rw [count_three_list, ite_eq_right h1, ite_eq_right h2]; omega

private theorem count_append_cons_of_ne {l₁ l₂ : List ℕ} {x v : ℕ}
    (h₁ : ∀ y ∈ l₁, y ≠ v) (h₂ : ∀ y ∈ l₂, y ≠ v) :
    (l₁ ++ x :: l₂).count v = if x = v then 1 else 0 := by
  rw [List.count_append, List.count_cons,
    List.count_eq_zero.mpr (fun hm ↦ h₁ v hm rfl),
    List.count_eq_zero.mpr (fun hm ↦ h₂ v hm rfl)]
  simp

private theorem tp_sync_k {C : List (List ℕ)} (htrip : ∀ S ∈ C, S.length = 3 ∧ S.Nodup)
    (labels : List (CanonTriple (tpM C)))
    (hcount_labels : ∀ v : ℕ,
      (tpItems C).count v = (labels.map fun c ↦ (tpCanonList C c).count v).sum)
    (k : Fin (tpM C)) :
    labels.count (.t0In k) = labels.count (.t3In k) ∧
    labels.count (.t1In k) = labels.count (.t3In k) ∧
    labels.count (.t2In k) = labels.count (.t3In k) ∧
    labels.count (.t3In k) ≤ 1 := by
  have hranks := tp_ranks htrip
  have hk2 := tp_sq_le k.isLt
  have hka := (hranks _ (List.getElem_mem k.isLt)).1
  have hsum_pair : ∀ (ls : List (CanonTriple (tpM C))) (c1 c2 : CanonTriple (tpM C)),
      (ls.map fun c ↦ (if c = c1 then 1 else 0) + (if c = c2 then 1 else 0)).sum =
      ls.count c1 + ls.count c2 := by
    intro ls c1 c2
    induction ls with
    | nil => rfl
    | cons c l ih =>
      simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
      by_cases h1 : c = c1 <;> by_cases h2 : c = c2 <;> simp [h1, h2] <;> omega
  have hpair : ∀ (v : ℕ) (c1 c2 : CanonTriple (tpM C)), (tpItems C).count v = 1 →
      (∀ c : CanonTriple (tpM C), (tpCanonList C c).count v =
        (if c = c1 then 1 else 0) + (if c = c2 then 1 else 0)) →
      labels.count c1 + labels.count c2 = 1 := by
    intro v c1 c2 hv hpt
    have h1 := hcount_labels v
    rw [hv, List.map_congr_left (fun c _ ↦ hpt c), hsum_pair labels] at h1
    exact h1.symm
  have heq_L0 : labels.count (.t0In k) + labels.count (.t0Out k) = 1 := by
    have hv : (tpItems C).count (tpL0 C k.val (tpAOf C (C[k.val]'k.isLt))) = 1 :=
      tp_cnt_kitem k _ _ _ 2 45 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) fun j ↦ by
          have hj2 := tp_sq_le j.isLt
          have hL0 : (tpL0 C j.val (tpAOf C (C[j.val]'j.isLt)) =
              tpL0 C k.val (tpAOf C (C[k.val]'k.isLt))) ↔ j = k := by
            rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)]
            exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; simp⟩
          change ([] ++ tpL0 C j.val (tpAOf C (C[j.val]'j.isLt)) :: _).count _ = _
          rw [count_append_cons_of_ne]
          · simp [hL0]
          · simp
          · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact tp_mr_ne_tag (by omega)
    refine hpair _ (.t0In k) (.t0Out k) hv fun c ↦ ?_
    cases c with
    | t0In j | t0Out j =>
      have hj2 := tp_sq_le j.isLt
      have hja := (hranks _ (List.getElem_mem j.isLt)).1
      have hL0 : (tpL0 C j.val (tpAOf C (C[j.val]'j.isLt)) =
          tpL0 C k.val (tpAOf C (C[k.val]'k.isLt))) ↔ j = k := by
        rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; simp⟩
      dsimp only [tpCanonList]
      rw [count_three_second (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
      simp [hL0]
    | t1In j | t1Out j | t2In j | t2Out j | t3In j | t3Out j | t4In j | t4Out j =>
      have hj2 := tp_sq_le j.isLt
      have hjb := (hranks _ (List.getElem_mem j.isLt)).2.1
      have hjc := (hranks _ (List.getElem_mem j.isLt)).2.2.1
      dsimp only [tpCanonList]
      rw [count_three_zero (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))
        (tp_mr_ne_tag (by omega))]
      simp
  have heq_S0hi : labels.count (.t0In k) + labels.count (.t3Out k) = 1 := by
    have hv : (tpItems C).count (tpS0_hi C k.val) = 1 :=
      tp_cnt_kitem k 0 k.val (k.val * k.val) 2 28 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) fun j ↦ by
          have hj2 := tp_sq_le j.isLt
          have hS : (tpS0_hi C j.val = tpS0_hi C k.val) ↔ j = k := by
            rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)]
            exact ⟨fun h ↦ Fin.ext h.2.1, fun h ↦ by subst h; simp⟩
          change ([tpL0 C j.val (tpAOf C (C[j.val]'j.isLt)),
            tpL1 C j.val (tpBOf C (C[j.val]'j.isLt)),
            tpL2 C j.val (tpCOf C (C[j.val]'j.isLt))] ++ tpS0_hi C j.val :: _).count _ = _
          rw [count_append_cons_of_ne]
          · simp [hS]
          · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl <;> exact tp_mr_ne_tag (by omega)
          · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact tp_mr_ne_tag (by omega)
    refine hpair _ (.t0In k) (.t3Out k) hv fun c ↦ ?_
    cases c with
    | t0In j =>
      have hj2 := tp_sq_le j.isLt
      have hja := (hranks _ (List.getElem_mem j.isLt)).1
      have hS : (tpS0_hi C j.val = tpS0_hi C k.val) ↔ j = k := by
        rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        exact ⟨fun h ↦ Fin.ext h.2.1, fun h ↦ by subst h; simp⟩
      dsimp only [tpCanonList]
      rw [count_three_third (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
      simp [hS]
    | t3Out j =>
      have hj2 := tp_sq_le j.isLt
      have hS : (tpS0_hi C j.val = tpS0_hi C k.val) ↔ j = k := by
        rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        exact ⟨fun h ↦ Fin.ext h.2.1, fun h ↦ by subst h; simp⟩
      dsimp only [tpCanonList]
      rw [count_three_first (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
      simp [hS]
    | t0Out j | t1In j | t1Out j | t2In j | t2Out j | t3In j | t4In j | t4Out j =>
      have hj2 := tp_sq_le j.isLt
      have hja := (hranks _ (List.getElem_mem j.isLt)).1
      have hjb := (hranks _ (List.getElem_mem j.isLt)).2.1
      have hjc := (hranks _ (List.getElem_mem j.isLt)).2.2.1
      dsimp only [tpCanonList]
      rw [count_three_zero (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))
        (tp_mr_ne_tag (by omega))]
      simp
  have heq_S0lo : labels.count (.t0Out k) + labels.count (.t3In k) = 1 := by
    have hv : (tpItems C).count (tpS0_lo C k.val) = 1 :=
      tp_cnt_kitem k 0 k.val (k.val * k.val) 1 28 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) fun j ↦ by
          have hj2 := tp_sq_le j.isLt
          have hS : (tpS0_lo C j.val = tpS0_lo C k.val) ↔ j = k := by
            rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)]
            exact ⟨fun h ↦ Fin.ext h.2.1, fun h ↦ by subst h; simp⟩
          change ([tpL0 C j.val (tpAOf C (C[j.val]'j.isLt)),
            tpL1 C j.val (tpBOf C (C[j.val]'j.isLt)),
            tpL2 C j.val (tpCOf C (C[j.val]'j.isLt)), tpS0_hi C j.val] ++
            tpS0_lo C j.val :: _).count _ = _
          rw [count_append_cons_of_ne]
          · simp [hS]
          · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl <;> exact tp_mr_ne_tag (by omega)
          · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> exact tp_mr_ne_tag (by omega)
    refine hpair _ (.t0Out k) (.t3In k) hv fun c ↦ ?_
    cases c with
    | t0Out j =>
      have hj2 := tp_sq_le j.isLt
      have hja := (hranks _ (List.getElem_mem j.isLt)).1
      have hS : (tpS0_lo C j.val = tpS0_lo C k.val) ↔ j = k := by
        rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        exact ⟨fun h ↦ Fin.ext h.2.1, fun h ↦ by subst h; simp⟩
      dsimp only [tpCanonList]
      rw [count_three_third (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
      simp [hS]
    | t3In j =>
      have hj2 := tp_sq_le j.isLt
      have hS : (tpS0_lo C j.val = tpS0_lo C k.val) ↔ j = k := by
        rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        exact ⟨fun h ↦ Fin.ext h.2.1, fun h ↦ by subst h; simp⟩
      dsimp only [tpCanonList]
      rw [count_three_first (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
      simp [hS]
    | t0In j | t1In j | t1Out j | t2In j | t2Out j | t3Out j | t4In j | t4Out j =>
      have hj2 := tp_sq_le j.isLt
      have hja := (hranks _ (List.getElem_mem j.isLt)).1
      have hjb := (hranks _ (List.getElem_mem j.isLt)).2.1
      have hjc := (hranks _ (List.getElem_mem j.isLt)).2.2.1
      dsimp only [tpCanonList]
      rw [count_three_zero (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))
        (tp_mr_ne_tag (by omega))]
      simp
  have heq_S1hi : labels.count (.t1In k) + labels.count (.t3Out k) = 1 := by
    have hv : (tpItems C).count (tpS1_hi C k.val) = 1 :=
      tp_cnt_kitem k 0 k.val (k.val * k.val) 2 40 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) fun j ↦ by
          have hj2 := tp_sq_le j.isLt
          have hS : (tpS1_hi C j.val = tpS1_hi C k.val) ↔ j = k := by
            rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)]
            exact ⟨fun h ↦ Fin.ext h.2.1, fun h ↦ by subst h; simp⟩
          change ([tpL0 C j.val (tpAOf C (C[j.val]'j.isLt)),
            tpL1 C j.val (tpBOf C (C[j.val]'j.isLt)),
            tpL2 C j.val (tpCOf C (C[j.val]'j.isLt)), tpS0_hi C j.val, tpS0_lo C j.val] ++
            tpS1_hi C j.val :: _).count _ = _
          rw [count_append_cons_of_ne]
          · simp [hS]
          · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact tp_mr_ne_tag (by omega)
          · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact tp_mr_ne_tag (by omega)
    refine hpair _ (.t1In k) (.t3Out k) hv fun c ↦ ?_
    cases c with
    | t1In j =>
      have hj2 := tp_sq_le j.isLt
      have hjb := (hranks _ (List.getElem_mem j.isLt)).2.1
      have hS : (tpS1_hi C j.val = tpS1_hi C k.val) ↔ j = k := by
        rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        exact ⟨fun h ↦ Fin.ext h.2.1, fun h ↦ by subst h; simp⟩
      dsimp only [tpCanonList]
      rw [count_three_third (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
      simp [hS]
    | t3Out j =>
      have hj2 := tp_sq_le j.isLt
      have hS : (tpS1_hi C j.val = tpS1_hi C k.val) ↔ j = k := by
        rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        exact ⟨fun h ↦ Fin.ext h.2.1, fun h ↦ by subst h; simp⟩
      dsimp only [tpCanonList]
      rw [count_three_second (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
      simp [hS]
    | t0In j | t0Out j | t1Out j | t2In j | t2Out j | t3In j | t4In j | t4Out j =>
      have hj2 := tp_sq_le j.isLt
      have hja := (hranks _ (List.getElem_mem j.isLt)).1
      have hjb := (hranks _ (List.getElem_mem j.isLt)).2.1
      have hjc := (hranks _ (List.getElem_mem j.isLt)).2.2.1
      dsimp only [tpCanonList]
      rw [count_three_zero (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))
        (tp_mr_ne_tag (by omega))]
      simp
  have heq_S2hi : labels.count (.t2In k) + labels.count (.t4Out k) = 1 := by
    have hv : (tpItems C).count (tpS2_hi C k.val) = 1 :=
      tp_cnt_kitem k 0 (2 * k.val) (2 * k.val * k.val) 2 31 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) fun j ↦ by
          have hj2 := tp_sq_le j.isLt
          have hS : (tpS2_hi C j.val = tpS2_hi C k.val) ↔ j = k := by
            rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)]
            exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; simp⟩
          change ([tpL0 C j.val (tpAOf C (C[j.val]'j.isLt)),
            tpL1 C j.val (tpBOf C (C[j.val]'j.isLt)),
            tpL2 C j.val (tpCOf C (C[j.val]'j.isLt)),
            tpS0_hi C j.val, tpS0_lo C j.val, tpS1_hi C j.val, tpS1_lo C j.val] ++
            tpS2_hi C j.val :: _).count _ = _
          rw [count_append_cons_of_ne]
          · simp [hS]
          · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact tp_mr_ne_tag (by omega)
          · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl <;> exact tp_mr_ne_tag (by omega)
    refine hpair _ (.t2In k) (.t4Out k) hv fun c ↦ ?_
    cases c with
    | t2In j =>
      have hj2 := tp_sq_le j.isLt
      have hjc := (hranks _ (List.getElem_mem j.isLt)).2.2.1
      have hS : (tpS2_hi C j.val = tpS2_hi C k.val) ↔ j = k := by
        rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; simp⟩
      dsimp only [tpCanonList]
      rw [count_three_third (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
      simp [hS]
    | t4Out j =>
      have hj2 := tp_sq_le j.isLt
      have hS : (tpS2_hi C j.val = tpS2_hi C k.val) ↔ j = k := by
        rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; simp⟩
      dsimp only [tpCanonList]
      rw [count_three_first (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
      simp [hS]
    | t0In j | t0Out j | t1In j | t1Out j | t2Out j | t3In j | t3Out j | t4In j =>
      have hj2 := tp_sq_le j.isLt
      have hja := (hranks _ (List.getElem_mem j.isLt)).1
      have hjb := (hranks _ (List.getElem_mem j.isLt)).2.1
      have hjc := (hranks _ (List.getElem_mem j.isLt)).2.2.1
      dsimp only [tpCanonList]
      rw [count_three_zero (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))
        (tp_mr_ne_tag (by omega))]
      simp
  have heq_Mhi : labels.count (.t3In k) + labels.count (.t4Out k) = 1 := by
    have hv : (tpItems C).count (tpM_hi C k.val) = 1 :=
      tp_cnt_kitem k (tpU C) (2 * tpM C - 2 * k.val) (2 * tpM C * tpM C - 2 * k.val * k.val) 3 32
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) fun j ↦ by
          have hj2 := tp_sq_le j.isLt
          have hM : (tpM_hi C j.val = tpM_hi C k.val) ↔ j = k := by
            rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)]
            exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; simp⟩
          change ([tpL0 C j.val (tpAOf C (C[j.val]'j.isLt)),
            tpL1 C j.val (tpBOf C (C[j.val]'j.isLt)),
            tpL2 C j.val (tpCOf C (C[j.val]'j.isLt)),
            tpS0_hi C j.val, tpS0_lo C j.val, tpS1_hi C j.val, tpS1_lo C j.val,
            tpS2_hi C j.val, tpS2_lo C j.val] ++ tpM_hi C j.val :: _).count _ = _
          rw [count_append_cons_of_ne]
          · simp [hM]
          · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact tp_mr_ne_tag (by omega)
          · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            subst hy; exact tp_mr_ne_tag (by omega)
    refine hpair _ (.t3In k) (.t4Out k) hv fun c ↦ ?_
    cases c with
    | t3In j =>
      have hj2 := tp_sq_le j.isLt
      have hM : (tpM_hi C j.val = tpM_hi C k.val) ↔ j = k := by
        rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; simp⟩
      dsimp only [tpCanonList]
      rw [count_three_third (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
      simp [hM]
    | t4Out j =>
      have hj2 := tp_sq_le j.isLt
      have hM : (tpM_hi C j.val = tpM_hi C k.val) ↔ j = k := by
        rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
        exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; simp⟩
      dsimp only [tpCanonList]
      rw [count_three_second (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
      simp [hM]
    | t0In j | t0Out j | t1In j | t1Out j | t2In j | t2Out j | t3Out j | t4In j =>
      have hj2 := tp_sq_le j.isLt
      have hja := (hranks _ (List.getElem_mem j.isLt)).1
      have hjb := (hranks _ (List.getElem_mem j.isLt)).2.1
      have hjc := (hranks _ (List.getElem_mem j.isLt)).2.2.1
      dsimp only [tpCanonList]
      rw [count_three_zero (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))
        (tp_mr_ne_tag (by omega))]
      simp
  omega

/-- Backward direction of the reduction: every YES-instance of `toThreePartition C` comes from a
YES-instance of `ThreeExactCover`. -/
theorem mem_of_toThreePartition {C : List (List ℕ)} (hmem3P : toThreePartition C ∈ ThreePartition) :
    C ∈ ThreeExactCover := by
  classical
  by_cases hemp : C.isEmpty = true
  · have hnil : C = [] := List.isEmpty_iff.mp hemp
    subst hnil
    exact ⟨fun S hS ↦ by simp at hS, ∅, fun S hS ↦ by simp at hS, fun u hu ↦ by simp at hu⟩
  · have hne : C.isEmpty = false := Bool.eq_false_iff.mpr hemp
    by_cases hvalid : (C.all isTriple3P && (tpU C % 3 == 0)) = true
    · have hvalid' := Bool.and_eq_true_iff.mp hvalid
      have htrip : ∀ S ∈ C, S.length = 3 ∧ S.Nodup := fun S hS ↦
        (isTriple3P_iff S).mp (List.all_eq_true.mp hvalid'.1 S hS)
      have hranks := tp_ranks htrip
      have hmem' : (⟨tpItems C, tpB C⟩ : ThreePartitionInstance) ∈ ThreePartition := by
        rwa [toThreePartition_of_valid hne hvalid] at hmem3P
      obtain ⟨ts, hperm, hsum⟩ := exists_triples_of_mem_ThreePartition hmem'
      have hclassify := tp_classify_triples htrip hperm hsum
      let labels : List (CanonTriple (tpM C)) :=
        ts.attach.map fun ⟨t, ht⟩ ↦ Classical.choose (hclassify t ht)
      have hcount_labels : ∀ v : ℕ,
          (tpItems C).count v = (labels.map fun c ↦ (tpCanonList C c).count v).sum := by
        intro v
        rw [hperm.count_eq, count_flattenTriples]
        simp only [labels, List.map_map]
        have h1 : (ts.map fun t ↦ ([t.1, t.2.1, t.2.2] : List ℕ).count v) =
            ts.attach.map fun ⟨t, _⟩ ↦ ([t.1, t.2.1, t.2.2] : List ℕ).count v := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2; simp
        rw [h1]
        congr 1
        refine List.map_congr_left fun ⟨t, ht⟩ _ ↦ ?_
        exact (Classical.choose_spec (hclassify t ht)).count_eq v
      let I : Finset (Fin (tpM C)) :=
        Finset.univ.filter fun k : Fin (tpM C) ↦ labels.count (.t3In k) = 1
      have hI_cov : ∀ u : Fin (tpU C),
          (I.filter fun k : Fin (tpM C) ↦ (univList C)[u.val]'u.isLt ∈ C[k.val]'k.isLt).card =
            1 := by
        intro u
        have hpt_u : ∀ c : CanonTriple (tpM C), (tpCanonList C c).count (tpE_real C u.val) =
            ∑ k : Fin (tpM C),
              ((if tpAOf C (C[k.val]'k.isLt) = u.val ∧ c = .t0In k then 1 else 0) +
               (if tpBOf C (C[k.val]'k.isLt) = u.val ∧ c = .t1In k then 1 else 0) +
               (if tpCOf C (C[k.val]'k.isLt) = u.val ∧ c = .t2In k then 1 else 0)) := by
          intro c
          cases c with
          | t0In j =>
            have hj2 := tp_sq_le j.isLt
            have hja := (hranks _ (List.getElem_mem j.isLt)).1
            have hEr : (tpE_real C (tpAOf C (C[j.val]'j.isLt)) = tpE_real C u.val) ↔
                tpAOf C (C[j.val]'j.isLt) = u.val := by
              rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega)]; simp
            dsimp only [tpCanonList]
            rw [count_three_first (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
            simp only [hEr]
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj.symm]
            · intro hf; exact absurd (Finset.mem_univ j) hf
          | t1In j =>
            have hj2 := tp_sq_le j.isLt
            have hjb := (hranks _ (List.getElem_mem j.isLt)).2.1
            have hEr : (tpE_real C (tpBOf C (C[j.val]'j.isLt)) = tpE_real C u.val) ↔
                tpBOf C (C[j.val]'j.isLt) = u.val := by
              rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega)]; simp
            dsimp only [tpCanonList]
            rw [count_three_first (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
            simp only [hEr]
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj.symm]
            · intro hf; exact absurd (Finset.mem_univ j) hf
          | t2In j =>
            have hj2 := tp_sq_le j.isLt
            have hjc := (hranks _ (List.getElem_mem j.isLt)).2.2.1
            have hEr : (tpE_real C (tpCOf C (C[j.val]'j.isLt)) = tpE_real C u.val) ↔
                tpCOf C (C[j.val]'j.isLt) = u.val := by
              rw [tp_mr_eq_iff (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega)]; simp
            dsimp only [tpCanonList]
            rw [count_three_first (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))]
            simp only [hEr]
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj.symm]
            · intro hf; exact absurd (Finset.mem_univ j) hf
          | t0Out j | t1Out j | t2Out j | t3In j | t3Out j | t4In j | t4Out j =>
            have hj2 := tp_sq_le j.isLt
            have hja := (hranks _ (List.getElem_mem j.isLt)).1
            have hjb := (hranks _ (List.getElem_mem j.isLt)).2.1
            have hjc := (hranks _ (List.getElem_mem j.isLt)).2.2.1
            dsimp only [tpCanonList]
            rw [count_three_zero (tp_mr_ne_tag (by omega)) (tp_mr_ne_tag (by omega))
              (tp_mr_ne_tag (by omega))]
            simp
        have h1 := hcount_labels (tpE_real C u.val)
        rw [tp_cnt_e_real u, List.map_congr_left (fun c _ ↦ hpt_u c)] at h1
        have hswap_l : ∀ (l : List (CanonTriple (tpM C)))
            (g : CanonTriple (tpM C) → Fin (tpM C) → ℕ),
            (l.map fun c ↦ ∑ k : Fin (tpM C), g c k).sum =
              ∑ k : Fin (tpM C), (l.map fun c ↦ g c k).sum := by
          intro l g; induction l with
          | nil => simp
          | cons c l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
        rw [hswap_l] at h1
        have hterm_k : ∀ k : Fin (tpM C),
            (labels.map fun c ↦
              (if tpAOf C (C[k.val]'k.isLt) = u.val ∧ c = .t0In k then 1 else 0) +
              (if tpBOf C (C[k.val]'k.isLt) = u.val ∧ c = .t1In k then 1 else 0) +
              (if tpCOf C (C[k.val]'k.isLt) = u.val ∧ c = .t2In k then 1 else 0)).sum =
            if k ∈ I ∧ (univList C)[u.val]'u.isLt ∈ C[k.val]'k.isLt then 1 else 0 := by
          intro k
          have hadd_l : ∀ (l : List (CanonTriple (tpM C))) (f g : CanonTriple (tpM C) → ℕ),
              (l.map fun c ↦ f c + g c).sum = (l.map f).sum + (l.map g).sum := by
            intro l f g; induction l with
            | nil => rfl
            | cons c l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
          have hite_c : ∀ (p : Prop) [Decidable p] (target : CanonTriple (tpM C)),
              (labels.map fun c ↦ if p ∧ c = target then 1 else 0).sum =
              if p then labels.count target else 0 := by
            intro p _ target
            by_cases hp : p
            · simp only [hp, true_and, ↓reduceIte]
              induction labels with
              | nil => rfl
              | cons c l ih =>
                simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
                by_cases h1 : c = target <;> simp [h1]; omega
            · simp [hp]
          rw [hadd_l, hadd_l, hite_c, hite_c, hite_c]
          obtain ⟨hs0, hs1, hs2, hsle⟩ := tp_sync_k htrip labels hcount_labels k
          obtain ⟨_, _, _, hab, hac, hbc, hmem_iff⟩ := hranks _ (List.getElem_mem k.isLt)
          have hkI : k ∈ I ↔ labels.count (.t3In k) = 1 := by simp [I]
          rw [hs0, hs1, hs2]
          by_cases ha : tpAOf C (C[k.val]'k.isLt) = u.val <;>
          by_cases hb : tpBOf C (C[k.val]'k.isLt) = u.val <;>
          by_cases hc : tpCOf C (C[k.val]'k.isLt) = u.val
          all_goals try omega
          all_goals
            simp only [ha, hb, hc, ↓reduceIte, hkI, hmem_iff u]
            by_cases h3 : labels.count (.t3In k) = 1 <;> simp [h3, eq_comm]; omega
        rw [Finset.sum_congr rfl fun k _ ↦ hterm_k k] at h1
        have hcard_eq : (∑ k : Fin (tpM C),
            if k ∈ I ∧ (univList C)[u.val]'u.isLt ∈ C[k.val]'k.isLt then 1 else 0) =
            (I.filter fun k : Fin (tpM C) ↦ (univList C)[u.val]'u.isLt ∈ C[k.val]'k.isLt).card := by
          rw [Finset.card_filter, show I = Finset.univ.filter (· ∈ I) by simp, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases h1 : k ∈ I <;> by_cases h2 : (univList C)[u.val]'u.isLt ∈ C[k.val]'k.isLt <;>
            simp [h1, h2]
        omega
      let D : Finset (List ℕ) := I.image fun k : Fin (tpM C) ↦ C[k.val]'k.isLt
      have hinj_I : Set.InjOn (fun k : Fin (tpM C) ↦ C[k.val]'k.isLt) (I : Set (Fin (tpM C))) := by
        intro k₁ hk₁ k₂ hk₂ heq
        dsimp only at heq
        by_contra hne
        have hmem_head : (C[k₁.val]'k₁.isLt).headD 0 ∈ C[k₁.val]'k₁.isLt := by
          obtain ⟨hSeq, _⟩ := triple_elems (htrip _ (List.getElem_mem k₁.isLt))
          rw [hSeq]; simp
        have hmemU : (C[k₁.val]'k₁.isLt).headD 0 ∈ univList C :=
          mem_univList.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem k₁.isLt, hmem_head⟩)
        obtain ⟨hlt, hget⟩ := rankOf_spec hmemU
        let u : Fin (tpU C) := ⟨rankOf (univList C) ((C[k₁.val]'k₁.isLt).headD 0), hlt⟩
        have h1 : k₁ ∈ I.filter fun k : Fin (tpM C) ↦
            (univList C)[u.val]'u.isLt ∈ C[k.val]'k.isLt :=
          Finset.mem_filter.mpr ⟨hk₁, hget.symm ▸ hmem_head⟩
        have h2 : k₂ ∈ I.filter fun k : Fin (tpM C) ↦
            (univList C)[u.val]'u.isLt ∈ C[k.val]'k.isLt :=
          Finset.mem_filter.mpr ⟨hk₂, by rw [← heq]; exact hget.symm ▸ hmem_head⟩
        have hcard2 := Finset.one_lt_card.mpr ⟨k₁, h1, k₂, h2, hne⟩
        have := hI_cov u; omega
      refine ⟨htrip, D, ?_, ?_⟩
      · intro S hS; rcases Finset.mem_image.mp hS with ⟨k, _, rfl⟩; exact List.getElem_mem k.isLt
      · intro x hx
        have hxU : x ∈ univList C := mem_univList.mpr hx
        obtain ⟨hlt, hget⟩ := rankOf_spec hxU
        let u : Fin (tpU C) := ⟨rankOf (univList C) x, hlt⟩
        have hbij : (D.filter (x ∈ ·)).card =
            (I.filter fun k : Fin (tpM C) ↦ (univList C)[u.val]'u.isLt ∈ C[k.val]'k.isLt).card := by
          symm
          refine Finset.card_bij (fun (k : Fin (tpM C)) _ ↦ C[k.val]'k.isLt) ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_filter] at hk ⊢
            exact ⟨Finset.mem_image.mpr ⟨k, hk.1, rfl⟩, hget ▸ hk.2⟩
          · intro k₁ hk₁ k₂ hk₂ heq
            exact hinj_I (Finset.mem_filter.mp hk₁).1 (Finset.mem_filter.mp hk₂).1 heq
          · intro S hS; rw [Finset.mem_filter] at hS
            rcases Finset.mem_image.mp hS.1 with ⟨k, hkI, rfl⟩
            exact ⟨k, Finset.mem_filter.mpr ⟨hkI, hget.symm ▸ hS.2⟩, rfl⟩
        rw [hbij]; exact hI_cov u
    · rw [toThreePartition_of_invalid hne (Bool.eq_false_iff.mpr hvalid)] at hmem3P
      exact absurd hmem3P fixedNo3P_notMem

/-- Correctness equivalence of the `ThreeExactCover → ThreePartition` reduction. -/
theorem toThreePartition_mem_iff (C : List (List ℕ)) :
    toThreePartition C ∈ ThreePartition ↔ C ∈ ThreeExactCover :=
  ⟨mem_of_toThreePartition, toThreePartition_of_mem⟩

/-- **Strong (unary) NP-hardness of 3-Partition**: `ThreePartition` under the unary encoding
`encUnaryThreePartition` is NP-hard, proved unconditionally under standard Lean axioms via
`toThreePartition` from `Cslib.Complexity.ThreeExactCover_npHard`. -/
theorem threePartition_unary_npHard : NPHard encUnaryThreePartition ThreePartition :=
  ThreeExactCover_npHard.trans
    ⟨toThreePartition, computableInPolyTime_toThreePartition,
      fun C ↦ (toThreePartition_mem_iff C).symm⟩

end Papers.arxiv_2608_24510
