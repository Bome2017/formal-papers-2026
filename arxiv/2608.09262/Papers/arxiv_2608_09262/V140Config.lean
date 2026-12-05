module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othman Q. Malhas, Bacim Alali, "Quantum
   uncertainty in a macroscopic domain", arXiv:2608.09262 (v1),
   https://arxiv.org/abs/2608.09262v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Configuration $\Sigma$ and Partial Boolean Algebra $\mathcal{V}_{140}$

Combinatorial construction of the $24$-letter, $24$-side $3 \times 3$ module configuration
$\Sigma$, word congruence, incidence properties, the $140$-element quotient $\mathcal{V}_{140}$,
local Boolean algebras on side blocks $\mathcal{B}_x$, well-definedness of quotient operations,
and top-loop parity incidence counts.

All proofs rely exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_09262

/-! ### Letters, sides, and the configuration $\Sigma$ -/

/-- The $24$ letters of the alphabet $\Lambda = \{A,\ldots,R,U,\ldots,Z\}$ (excluding $S, T$). -/
inductive Letter : Type
  | A | B | C | D | E | F | G | H | I | J | K | L
  | M | N | O | P | Q | R | U | V | W | X | Y | Z
  deriving DecidableEq, Repr

private def allLettersList : List Letter :=
  [.A, .B, .C, .D, .E, .F, .G, .H, .I, .J, .K, .L,
   .M, .N, .O, .P, .Q, .R, .U, .V, .W, .X, .Y, .Z]
private theorem mem_allLettersList (a : Letter) : a ∈ allLettersList := by cases a <;> decide
private def letterToFin : Letter → Fin 24
  | .A => 0  | .B => 1  | .C => 2  | .D => 3  | .E => 4  | .F => 5  | .G => 6  | .H => 7
  | .I => 8  | .J => 9  | .K => 10 | .L => 11 | .M => 12 | .N => 13 | .O => 14 | .P => 15
  | .Q => 16 | .R => 17 | .U => 18 | .V => 19 | .W => 20 | .X => 21 | .Y => 22 | .Z => 23
private def finToLetter (i : Fin 24) : Letter := allLettersList[i.1]'(by decide +revert)

/-- Canonical equivalence between `Letter` and `Fin 24`. -/
def Letter.finEquiv : Letter ≃ Fin 24 where
  toFun := letterToFin; invFun := finToLetter
  left_inv a := by cases a <;> rfl
  right_inv i := by revert i; decide
instance instFintypeLetter : Fintype Letter := Fintype.ofEquiv (Fin 24) Letter.finEquiv.symm
/-- There are exactly $24$ letters in $\Lambda$. -/
theorem letter_card : Fintype.card Letter = 24 :=
  (Fintype.card_congr Letter.finEquiv).trans (Fintype.card_fin 24)

/-- The $24$ sides of configuration $\Sigma$: $6$ column sides and $18$ module loop sides. -/
inductive Side : Type
  | L1 | L2 | L3 | R1 | R2 | R3
  | m11t | m11b | m12t | m12b | m13t | m13b
  | m21t | m21b | m22t | m22b | m23t | m23b
  | m31t | m31b | m32t | m32b | m33t | m33b
  deriving DecidableEq, Repr

private def allSidesList : List Side :=
  [.L1, .L2, .L3, .R1, .R2, .R3, .m11t, .m11b, .m12t, .m12b, .m13t, .m13b,
   .m21t, .m21b, .m22t, .m22b, .m23t, .m23b, .m31t, .m31b, .m32t, .m32b, .m33t, .m33b]
private theorem mem_allSidesList (x : Side) : x ∈ allSidesList := by cases x <;> decide
private theorem allSidesList_nodup : allSidesList.Nodup := by decide
private def sideToFin : Side → Fin 24
  | .L1 => 0    | .L2 => 1    | .L3 => 2    | .R1 => 3    | .R2 => 4    | .R3 => 5
  | .m11t => 6  | .m11b => 7  | .m12t => 8  | .m12b => 9  | .m13t => 10 | .m13b => 11
  | .m21t => 12 | .m21b => 13 | .m22t => 14 | .m22b => 15 | .m23t => 16 | .m23b => 17
  | .m31t => 18 | .m31b => 19 | .m32t => 20 | .m32b => 21 | .m33t => 22 | .m33b => 23
private def finToSide (i : Fin 24) : Side := allSidesList[i.1]'(by decide +revert)

/-- Canonical equivalence between `Side` and `Fin 24`. -/
def Side.finEquiv : Side ≃ Fin 24 where
  toFun := sideToFin; invFun := finToSide
  left_inv x := by cases x <;> rfl
  right_inv i := by revert i; decide
instance instFintypeSide : Fintype Side := Fintype.ofEquiv (Fin 24) Side.finEquiv.symm
/-- There are exactly $24$ sides in $\mathcal{S}$. -/
theorem side_fintype_card : Fintype.card Side = 24 :=
  (Fintype.card_congr Side.finEquiv).trans (Fintype.card_fin 24)

/-- The $4$-letter subset of $\Lambda$ corresponding to each side $x \in \mathcal{S}$. -/
@[expose] def sideSet : Side → Finset Letter
  | .L1   => {.A, .B, .C, .U} | .L2   => {.D, .E, .F, .V} | .L3   => {.G, .H, .I, .W}
  | .R1   => {.J, .K, .L, .X} | .R2   => {.M, .N, .O, .Y} | .R3   => {.P, .Q, .R, .Z}
  | .m11t => {.A, .J, .K, .B} | .m11b => {.C, .L, .X, .U}
  | .m12t => {.A, .M, .N, .C} | .m12b => {.B, .O, .Y, .U}
  | .m13t => {.B, .P, .Q, .C} | .m13b => {.A, .R, .Z, .U}
  | .m21t => {.D, .J, .L, .E} | .m21b => {.F, .K, .X, .V}
  | .m22t => {.D, .M, .O, .F} | .m22b => {.E, .N, .Y, .V}
  | .m23t => {.E, .P, .R, .F} | .m23b => {.D, .Q, .Z, .V}
  | .m31t => {.G, .K, .L, .H} | .m31b => {.I, .J, .X, .W}
  | .m32t => {.G, .N, .O, .I} | .m32b => {.H, .M, .Y, .W}
  | .m33t => {.H, .Q, .R, .I} | .m33b => {.G, .P, .Z, .W}

private def sideList (x : Side) : List Letter :=
  allLettersList.filter fun a ↦ decide (a ∈ sideSet x)
private theorem sideList_toFinset (x : Side) : (sideList x).toFinset = sideSet x := by
  ext a; simp [sideList, mem_allLettersList]

/-- Every side in $\mathcal{S}$ has cardinality $4$. -/
theorem side_card (x : Side) : (sideSet x).card = 4 := by cases x <;> decide
/-- The $9$ top-loop sides $\mathcal{L}$ used in the parity obstruction. -/
@[expose] def topLoops : Finset Side :=
  {.m11t, .m12t, .m13t, .m21t, .m22t, .m23t, .m31t, .m32t, .m33t}
/-- There are $9$ top-loop sides in $\mathcal{L}$. -/
theorem topLoops_card : topLoops.card = 9 := by decide
/-- The $18$ letters $A,\ldots,R$ appearing in the top loops. -/
@[expose] def firstEighteen : Finset Letter :=
  {.A, .B, .C, .D, .E, .F, .G, .H, .I, .J, .K, .L, .M, .N, .O, .P, .Q, .R}
/-- The $6$ letters $U,\ldots,Z$ excluded from the top loops. -/
@[expose] def lastSix : Finset Letter := {.U, .V, .W, .X, .Y, .Z}

/-- Each of $A,\ldots,R$ lies in $2$ top loops, while each of $U,\ldots,Z$ lies in $0$. -/
theorem card_topLoops_containing (a : Letter) :
    (topLoops.filter fun x : Side ↦ a ∈ sideSet x).card =
      if a ∈ firstEighteen then 2 else 0 := by cases a <;> decide
/-- Each letter in $A,\ldots,R$ lies in exactly $2$ top loops. -/
theorem card_topLoops_containing_firstEighteen {a : Letter} (ha : a ∈ firstEighteen) :
    (topLoops.filter fun x : Side ↦ a ∈ sideSet x).card = 2 := by
  rw [card_topLoops_containing, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
/-- Each letter in $U,\ldots,Z$ lies in $0$ top loops. -/
theorem card_topLoops_containing_lastSix {a : Letter} (ha : a ∈ lastSix) :
    (topLoops.filter fun x : Side ↦ a ∈ sideSet x).card = 0 := by
  rw [card_topLoops_containing, ite_eq_right_iff.mpr fun h ↦ by revert h ha; cases a <;> decide]

/-! ### Bitmask encoding over $\Lambda$ and $\mathcal{S}$ -/

private def foldBits {α : Type*} (idx : α → ℕ) (p : α → Bool) : List α → ℕ
  | [] => 0 | a :: t => if p a then foldBits idx p t ||| (1 <<< idx a) else foldBits idx p t
private def letterMask (w : Finset Letter) : ℕ :=
  foldBits (fun a ↦ (letterToFin a).1) (fun a ↦ decide (a ∈ w)) allLettersList
private def maskLetters (m : ℕ) : Finset Letter :=
  Finset.univ.filter fun a : Letter ↦ m.testBit (letterToFin a).1
private def pop4 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4 | _ => 0
private def maskCard (m : ℕ) : ℕ :=
  pop4 (m % 16) + pop4 ((m / 16) % 16) + pop4 ((m / 256) % 16) +
  pop4 ((m / 4096) % 16) + pop4 ((m / 65536) % 16) + pop4 ((m / 1048576) % 16)
private def listLetterMask (l : List Letter) : ℕ :=
  l.foldl (fun m a ↦ m ||| (1 <<< (letterToFin a).1)) 0
private def sideMask : Side → ℕ
  | .L1 => 262151  | .L2 => 524344  | .L3 => 1049024 | .R1 => 2100736 | .R2 => 4222976
  | .R3 => 8617984 | .m11t => 1539  | .m11b => 2361348 | .m12t => 12293 | .m12b => 4472834
  | .m13t => 98310 | .m13b => 8781825 | .m21t => 2584 | .m21b => 2622496 | .m22t => 20520
  | .m22b => 4726800 | .m23t => 163888 | .m23b => 8978440 | .m31t => 3264 | .m31b => 3146496
  | .m32t => 24896 | .m32b => 5247104 | .m33t => 196992 | .m33b => 9470016
private def subMasks : List ℕ → List ℕ
  | [] => [0] | i :: t => let r := subMasks t; r ++ r.map (· ||| (1 <<< i))

private theorem letterToFin_finToLetter (i : ℕ) (hi : i < 24) :
    (letterToFin (finToLetter ⟨i, hi⟩)).1 = i :=
  congrArg Fin.val (Letter.finEquiv.right_inv ⟨i, hi⟩)
private theorem testBit_ge24 {m i : ℕ} (hm : m < 2 ^ 24) (hi : 24 ≤ i) : m.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hi))
private theorem foldBits_testBit {α : Type*} (idx : α → ℕ) (p : α → Bool) (l : List α)
    (i : ℕ) : (foldBits idx p l).testBit i = l.any fun a ↦ p a && decide (idx a = i) := by
  induction l with
  | nil => simp [foldBits]
  | cons a t ih => simp only [foldBits, List.any_cons]; cases p a <;>
      simp [ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm, Bool.or_comm]
private theorem foldBits_lt {α : Type*} (idx : α → ℕ) (hidx : ∀ a, idx a < 24) (p : α → Bool) :
    ∀ l : List α, foldBits idx p l < 2 ^ 24
  | [] => by simp [foldBits]
  | a :: t => by
    simp only [foldBits]; split_ifs <;> [exact Nat.or_lt_two_pow (foldBits_lt idx hidx p t)
      (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) (hidx a));
      exact foldBits_lt idx hidx p t]
private theorem letterMask_lt (w : Finset Letter) : letterMask w < 2 ^ 24 :=
  foldBits_lt _ (fun a ↦ (letterToFin a).2) _ _
private theorem letterMask_testBit (w : Finset Letter) (a : Letter) :
    (letterMask w).testBit (letterToFin a).1 = decide (a ∈ w) := by
  rw [letterMask, foldBits_testBit, Bool.eq_iff_iff, List.any_eq_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨b, _, hbw, hba⟩ ↦ by rwa [← Letter.finEquiv.injective (Fin.ext hba)],
    fun ha ↦ ⟨a, mem_allLettersList a, ha, rfl⟩⟩
private theorem eq_of_testBit_lt24 {m₁ m₂ : ℕ} (h1 : m₁ < 2 ^ 24) (h2 : m₂ < 2 ^ 24)
    (h : ∀ a : Letter, m₁.testBit (letterToFin a).1 = m₂.testBit (letterToFin a).1) :
    m₁ = m₂ :=
  Nat.eq_of_testBit_eq fun i ↦ if hi : i < 24 then by
      rw [← letterToFin_finToLetter i hi]; exact h _
    else by rw [testBit_ge24 h1 (Nat.le_of_not_lt hi), testBit_ge24 h2 (Nat.le_of_not_lt hi)]
private theorem letterMask_injective : Function.Injective letterMask := fun _ _ h ↦
  Finset.ext fun a ↦ by simpa [letterMask_testBit] using congrArg (·.testBit (letterToFin a).1) h
private theorem letterMask_inter (u v : Finset Letter) :
    letterMask (u ∩ v) = letterMask u &&& letterMask v :=
  eq_of_testBit_lt24 (letterMask_lt _) (Nat.and_lt_two_pow _ (letterMask_lt _)) fun a ↦ by
    simp [letterMask_testBit, Nat.testBit_and]
private theorem letterMask_sdiff {u v : Finset Letter} (huv : u ⊆ v) :
    letterMask (v \ u) = letterMask v ^^^ letterMask u :=
  eq_of_testBit_lt24 (letterMask_lt _) (Nat.xor_lt_two_pow (letterMask_lt _) (letterMask_lt _))
    fun a ↦ by by_cases hau : a ∈ u <;> by_cases hav : a ∈ v <;>
      simp_all [letterMask_testBit, Nat.testBit_xor, Finset.subset_iff]
private theorem letterMask_subset_iff (u v : Finset Letter) :
    u ⊆ v ↔ (letterMask u &&& letterMask v) = letterMask u := by
  rw [← Finset.inter_eq_left, ← letterMask_inter]; exact letterMask_injective.eq_iff.symm
private theorem maskLetters_letterMask (w : Finset Letter) : maskLetters (letterMask w) = w := by
  ext a; simp [maskLetters, letterMask_testBit]
private theorem letterMask_maskLetters {m : ℕ} (hm : m < 2 ^ 24) :
    letterMask (maskLetters m) = m :=
  eq_of_testBit_lt24 (letterMask_lt _) hm fun a ↦ by simp [letterMask_testBit, maskLetters]
private theorem pop4_chunk (m k : ℕ) :
    pop4 ((m / 2 ^ k) % 16) = [k, k + 1, k + 2, k + 3].countP (m.testBit ·) := by
  have h : ∀ r < 16, pop4 r = [0, 1, 2, 3].countP (r.testBit ·) := by decide
  have hb (i : ℕ) (hi : i < 4) : ((m / 2 ^ k) % 16).testBit i = m.testBit (k + i) := by
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hi,
      Bool.true_and, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  rw [h _ (Nat.mod_lt _ (by decide))]; simp only [List.countP_cons, List.countP_nil, Nat.add_zero,
    hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
private theorem maskCard_eq_countP (m : ℕ) :
    maskCard m = (List.range 24).countP (m.testBit ·) := by
  have hr : List.range 24 = [0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++
      [12,13,14,15] ++ [16,17,18,19] ++ [20,21,22,23] := by decide
  rw [hr]; simp only [List.countP_append, ← pop4_chunk, Nat.pow_zero, Nat.div_one]; rfl
private theorem filter_card_eq_list {α : Type*} [Fintype α] {l : List ℕ} (hl : l.Nodup)
    (f : α → ℕ) (hf : Function.Injective f) (g : ∀ k ∈ l, α) (hg : ∀ k hk, f (g k hk) = k)
    {p : α → Prop} [DecidablePred p] (q : ℕ → Bool)
    (hq : ∀ a : α, p a ↔ f a ∈ l ∧ q (f a) = true) :
    (Finset.univ.filter p).card = (l.filter q).length := by
  rw [← List.toFinset_card_of_nodup (hl.filter q)]
  refine Finset.card_bij (fun a _ ↦ f a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ hf h) fun k hk ↦ ?_
  · exact List.mem_toFinset.mpr <| List.mem_filter.mpr ((hq a).mp (Finset.mem_filter.mp ha).2)
  · rcases List.mem_filter.mp (List.mem_toFinset.mp hk) with ⟨hkl, hqk⟩
    exact ⟨g k hkl, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hq _).mpr ((hg k hkl).symm ▸ ⟨hkl, hqk⟩)⟩, hg k hkl⟩
private theorem maskCard_eq_card (w : Finset Letter) : maskCard (letterMask w) = w.card := by
  rw [maskCard_eq_countP, List.countP_eq_length_filter,
    show w.card = (Finset.univ.filter (· ∈ w)).card by congr 1; ext a; simp]
  exact (filter_card_eq_list List.nodup_range (fun a : Letter ↦ (letterToFin a).1)
    (fun _ _ h ↦ Letter.finEquiv.injective (Fin.ext h))
    (fun i hi ↦ finToLetter ⟨i, List.mem_range.mp hi⟩)
    (fun i hi ↦ letterToFin_finToLetter i (List.mem_range.mp hi)) _
    fun a ↦ by simp [List.mem_range, (letterToFin a).2, letterMask_testBit]).symm
private theorem letterMask_sideSet (x : Side) : letterMask (sideSet x) = sideMask x := by
  cases x <;> decide
private theorem subset_sideSet_iff_mask {x : Side} {w : Finset Letter} :
    w ⊆ sideSet x ↔ (letterMask w &&& sideMask x) = letterMask w := by
  rw [letterMask_subset_iff, letterMask_sideSet]
private theorem foldrMask_mem_subMasks (w : Finset Letter) : ∀ l : List Letter,
    foldBits (fun a ↦ (letterToFin a).1) (fun a ↦ decide (a ∈ w)) l ∈
      subMasks (l.map fun a ↦ (letterToFin a).1)
  | [] => by simp [foldBits, subMasks]
  | a :: t => by simp only [foldBits, List.map_cons, subMasks, List.mem_append, List.mem_map]
                 split_ifs <;> [exact Or.inr ⟨_, foldrMask_mem_subMasks w t, rfl⟩;
                   exact Or.inl (foldrMask_mem_subMasks w t)]
private theorem foldrMask_sideList {x : Side} {w : Finset Letter} (hw : w ⊆ sideSet x) :
    foldBits (fun a ↦ (letterToFin a).1) (fun a ↦ decide (a ∈ w)) (sideList x) = letterMask w :=
  eq_of_testBit_lt24 (foldBits_lt _ (fun a ↦ (letterToFin a).2) _ _) (letterMask_lt w) fun _ ↦ by
    rw [foldBits_testBit, letterMask, foldBits_testBit, Bool.eq_iff_iff, List.any_eq_true,
      List.any_eq_true]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨b, _, hbw, hba⟩ ↦ ⟨b, mem_allLettersList b, hbw, hba⟩, fun ⟨b, _, hbw, hba⟩ ↦
      ⟨b, List.mem_toFinset.mp (sideList_toFinset x ▸ hw hbw), hbw, hba⟩⟩
private theorem bit_lt_of_testBit {m i : ℕ} (hm : m < 2 ^ 24) (hb : m.testBit i = true) :
    i < 24 := by_contra fun hi ↦ by rw [testBit_ge24 hm (Nat.le_of_not_lt hi)] at hb; cases hb
private theorem exists_bit_of_ne_zero {m : ℕ} (hm : m < 2 ^ 24) (hne : m ≠ 0) :
    ∃ i < 24, m.testBit i = true := by_contra fun h ↦ hne <| Nat.eq_of_testBit_eq fun i ↦ by
  push Not at h; rw [Nat.zero_testBit]
  exact if hi : i < 24 then Bool.eq_false_iff.mpr (h i hi) else testBit_ge24 hm (by omega)
private theorem maskCard_pos_of_ne_zero {m : ℕ} (hm : m < 2 ^ 24) (hne : m ≠ 0) :
    0 < maskCard m := let ⟨i, hi, hb⟩ := exists_bit_of_ne_zero hm hne
  by rw [maskCard_eq_countP, List.countP_pos_iff]; exact ⟨i, List.mem_range.mpr hi, hb⟩
private theorem unique_bit_of_maskCard_eq_one {m : ℕ} (hm : m < 2 ^ 24) (hc : maskCard m = 1)
    {i j : ℕ} (hi : m.testBit i = true) (hj : m.testBit j = true) : i = j := by
  rw [maskCard_eq_countP, List.countP_eq_length_filter] at hc
  rcases List.length_eq_one_iff.mp hc with ⟨k, hk⟩
  have memk {t} (ht : m.testBit t = true) : t = k := List.mem_singleton.mp
    (hk ▸ List.mem_filter.mpr ⟨List.mem_range.mpr (bit_lt_of_testBit hm ht), ht⟩)
  exact (memk hi).trans (memk hj).symm
private theorem two_bits_of_maskCard_eq_two {m : ℕ} (hc : maskCard m = 2) :
    ∃ i < 24, ∃ j < 24, i ≠ j ∧ m.testBit i = true ∧ m.testBit j = true := by
  rw [maskCard_eq_countP, List.countP_eq_length_filter] at hc
  rcases List.length_eq_two.mp hc with ⟨i, j, hij⟩
  have hm {t} (ht : t ∈ [i, j]) : t < 24 ∧ m.testBit t = true := by
    rw [← hij, List.mem_filter, List.mem_range] at ht; exact ht
  have hnd := (List.nodup_cons.mp (hij ▸ List.nodup_range.filter _)).1
  exact ⟨i, (hm (by simp)).1, j, (hm (by simp)).1, hnd ∘ List.mem_singleton.mpr,
    (hm (by simp)).2, (hm (by simp)).2⟩

/-! ### Words, complements, and word congruence -/

/-- A subset of $\Lambda$ is a **word** if it is contained in at least one side
$x \in \mathcal{S}$. -/
@[expose, reducible] def IsWord (w : Finset Letter) : Prop := ∃ x : Side, w ⊆ sideSet x
/-- The set of all words $\mathcal{W}$ in configuration $\Sigma$. -/
@[expose, reducible] def Word : Type := {w : Finset Letter // IsWord w}
instance instDecidableEqWord : DecidableEq Word := Subtype.instDecidableEq

private theorem nodup_bucket_flatten (f : ℕ → List ℕ) (hf : ∀ r x, x ∈ f r → x % 17 = r)
    (hnd : ∀ r, (f r).Nodup) : ∀ {rs : List ℕ}, rs.Nodup → (rs.flatMap f).Nodup
  | [], _ => List.nodup_nil
  | r :: _, hrs => let ⟨hr, ht⟩ := List.nodup_cons.mp hrs; List.nodup_append.mpr
    ⟨hnd r, nodup_bucket_flatten f hf hnd ht, fun x hxr y hxt hxy ↦
      let ⟨r', hr', hxr'⟩ := List.mem_flatMap.mp hxt
      hr (((hf r x hxr).symm.trans (hxy ▸ hf r' y hxr')) ▸ hr')⟩
private def sideSubMasks (x : Side) : List ℕ :=
  subMasks ((sideList x).map fun a ↦ (letterToFin a).1)
private def wordBucket (r : ℕ) : List ℕ :=
  ((allSidesList.map sideSubMasks).flatMap (·.filter (· % 17 == r))).dedup
private def wordsMaskList : List ℕ := (List.range 17).flatMap wordBucket
private theorem check_sideSubMasks : (((List.range 17).map fun r ↦ (wordBucket r).length).sum ==
    253) && (allSidesList.all fun x ↦ decide (sideSubMasks x).Nodup &&
    (sideSubMasks x).all fun m ↦ decide (m < 2 ^ 24) && ((m &&& sideMask x) == m)) = true := by
  decide
private theorem sideSubMasks_nodup (x : Side) : (sideSubMasks x).Nodup :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp
    ((Bool.and_eq_true _ _).mp check_sideSubMasks).2 x (mem_allSidesList x))).1
private theorem sideSubMask_spec {x : Side} {m : ℕ} (hm : m ∈ sideSubMasks x) :
    m < 2 ^ 24 ∧ (m &&& sideMask x) = m :=
  let h := (Bool.and_eq_true _ _).mp <| List.all_eq_true.mp ((Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp check_sideSubMasks).2 x
      (mem_allSidesList x))).2 m hm; ⟨of_decide_eq_true h.1, beq_iff_eq.mp h.2⟩
private theorem mem_sideSubMasks_iff {x : Side} {w : Finset Letter} :
    letterMask w ∈ sideSubMasks x ↔ w ⊆ sideSet x :=
  ⟨fun hm ↦ subset_sideSet_iff_mask.mpr (sideSubMask_spec hm).2,
   fun hw ↦ foldrMask_sideList hw ▸ foldrMask_mem_subMasks w (sideList x)⟩
private theorem mem_wordsMaskList_raw {m : ℕ} :
    m ∈ wordsMaskList ↔ ∃ x ∈ allSidesList, m ∈ sideSubMasks x := by
  simp only [wordsMaskList, wordBucket, List.mem_flatMap, List.mem_dedup, List.mem_map,
    List.mem_filter, List.mem_range, beq_iff_eq]
  exact ⟨fun ⟨_, _, _, ⟨x, hx, rfl⟩, hm, _⟩ ↦ ⟨x, hx, hm⟩,
    fun ⟨x, hx, hm⟩ ↦ ⟨m % 17, Nat.mod_lt _ (by decide), _, ⟨x, hx, rfl⟩, hm, rfl⟩⟩
private theorem mem_wordsMaskList_iff (w : Finset Letter) :
    letterMask w ∈ wordsMaskList ↔ IsWord w := by
  simp only [mem_wordsMaskList_raw, mem_sideSubMasks_iff, IsWord]
  exact ⟨fun ⟨x, _, h⟩ ↦ ⟨x, h⟩, fun ⟨x, h⟩ ↦ ⟨x, mem_allSidesList x, h⟩⟩
private theorem wordsMaskList_lt {m : ℕ} (hm : m ∈ wordsMaskList) : m < 2 ^ 24 :=
  let ⟨_, _, hmx⟩ := mem_wordsMaskList_raw.mp hm; (sideSubMask_spec hmx).1
private theorem wordsMaskList_nodup : wordsMaskList.Nodup :=
  nodup_bucket_flatten wordBucket (fun r x hx ↦ by
    simp only [wordBucket, List.mem_dedup, List.mem_flatMap, List.mem_filter, beq_iff_eq] at hx
    exact hx.choose_spec.2.2) (fun _ ↦ List.nodup_dedup _) List.nodup_range
private theorem wordsList_nodup : (wordsMaskList.map maskLetters).Nodup :=
  (List.nodup_map_iff_inj_on wordsMaskList_nodup).mpr fun m₁ h1 m₂ h2 heq ↦ by
    simpa [letterMask_maskLetters (wordsMaskList_lt h1),
      letterMask_maskLetters (wordsMaskList_lt h2)] using congrArg letterMask heq

/-- Explicit `Finset` of all $253$ words obtained as subsets of the $24$ sides. -/
def wordsFinset : Finset (Finset Letter) :=
  ⟨Multiset.ofList (wordsMaskList.map maskLetters), Multiset.coe_nodup.mpr wordsList_nodup⟩
/-- Membership in `wordsFinset` characterizes `IsWord`. -/
@[simp] theorem mem_wordsFinset_iff (w : Finset Letter) : w ∈ wordsFinset ↔ IsWord w :=
  List.mem_map.trans ⟨fun ⟨m, hm, heq⟩ ↦ by rwa [← heq, ← mem_wordsMaskList_iff,
    letterMask_maskLetters (wordsMaskList_lt hm)],
    fun hw ↦ ⟨letterMask w, (mem_wordsMaskList_iff w).mpr hw, maskLetters_letterMask w⟩⟩
instance instDecidablePredIsWord : DecidablePred IsWord :=
  fun w ↦ decidable_of_iff (w ∈ wordsFinset) (mem_wordsFinset_iff w)
instance instFintypeWord : Fintype Word := Fintype.subtype wordsFinset mem_wordsFinset_iff

/-- There are exactly $253$ distinct words in configuration $\Sigma$. -/
theorem word_card : Fintype.card Word = 253 := (Fintype.card_of_subtype wordsFinset
  mem_wordsFinset_iff).trans <| (Multiset.coe_card _).trans <| (List.length_map _).trans <|
  List.length_flatMap.trans (beq_iff_eq.mp ((Bool.and_eq_true _ _).mp check_sideSubMasks).1)

/-- Complement $w^x = x \setminus w$ of a word $w$ on a side $x$. -/
@[expose, reducible] def sideCompl (x : Side) (w : Finset Letter) : Finset Letter := sideSet x \ w
theorem sideCompl_def (x : Side) (w : Finset Letter) : sideCompl x w = sideSet x \ w := rfl
/-- Two words $u, v$ are **congruent** ($u \approx v$) if they have equal complements on some
sides containing them. -/
@[expose] def Cong (u v : Word) : Prop :=
  ∃ x y : Side, u.1 ⊆ sideSet x ∧ v.1 ⊆ sideSet y ∧ sideCompl x u.1 = sideCompl y v.1
theorem cong_iff (u v : Word) : Cong u v ↔
    ∃ x y : Side, u.1 ⊆ sideSet x ∧ v.1 ⊆ sideSet y ∧ sideSet x \ u.1 = sideSet y \ v.1 := Iff.rfl

/-! ### Canonical keys and the incidence lemma -/

private def pairs18Raw : List (List Letter × List Letter) :=
  [([.A, .B], [.L, .X]), ([.A, .C], [.O, .Y]), ([.A, .U], [.P, .Q]), ([.B, .C], [.R, .Z]),
   ([.B, .U], [.M, .N]), ([.C, .U], [.J, .K]), ([.D, .E], [.K, .X]), ([.D, .F], [.N, .Y]),
   ([.D, .V], [.P, .R]), ([.E, .F], [.Q, .Z]), ([.E, .V], [.M, .O]), ([.F, .V], [.J, .L]),
   ([.G, .H], [.J, .X]), ([.G, .I], [.M, .Y]), ([.G, .W], [.Q, .R]), ([.H, .I], [.P, .Z]),
   ([.H, .W], [.N, .O]), ([.I, .W], [.K, .L])]
private def pairs18Masks : List (ℕ × ℕ) :=
  pairs18Raw.map fun q ↦ (listLetterMask q.1, listLetterMask q.2)

/-- The $18$ non-singleton congruent pairs of two-letter words. -/
@[expose] def pairs18 : Finset (Finset Letter × Finset Letter) :=
  {({.A, .B}, {.L, .X}), ({.A, .C}, {.O, .Y}), ({.A, .U}, {.P, .Q}), ({.B, .C}, {.R, .Z}),
   ({.B, .U}, {.M, .N}), ({.C, .U}, {.J, .K}), ({.D, .E}, {.K, .X}), ({.D, .F}, {.N, .Y}),
   ({.D, .V}, {.P, .R}), ({.E, .F}, {.Q, .Z}), ({.E, .V}, {.M, .O}), ({.F, .V}, {.J, .L}),
   ({.G, .H}, {.J, .X}), ({.G, .I}, {.M, .Y}), ({.G, .W}, {.Q, .R}), ({.H, .I}, {.P, .Z}),
   ({.H, .W}, {.N, .O}), ({.I, .W}, {.K, .L})}
/-- There are exactly $18$ non-singleton two-letter congruence pairs. -/
theorem pairs18_card : pairs18.card = 18 := by decide

private theorem pairs18_eq_raw :
    pairs18 = (pairs18Raw.map fun q ↦ (q.1.toFinset, q.2.toFinset)).toFinset := by decide
private theorem pairs18Raw_mask : (pairs18Raw.all fun q ↦
    decide (letterMask q.1.toFinset = listLetterMask q.1 ∧
      letterMask q.2.toFinset = listLetterMask q.2)) = true := by decide
private theorem mem_pairs18_iff_mask (u v : Finset Letter) :
    (u, v) ∈ pairs18 ↔ (letterMask u, letterMask v) ∈ pairs18Masks := by
  rw [pairs18_eq_raw, List.mem_toFinset, List.mem_map, pairs18Masks, List.mem_map]
  constructor <;> rintro ⟨q, hq, heq⟩ <;>
    have hm := of_decide_eq_true (List.all_eq_true.mp pairs18Raw_mask q hq)
  · cases heq; exact ⟨q, hq, Prod.ext hm.1.symm hm.2.symm⟩
  · exact ⟨q, hq, Prod.ext (letterMask_injective (hm.1.trans (congrArg Prod.fst heq)))
      (letterMask_injective (hm.2.trans (congrArg Prod.snd heq)))⟩
private def keyBase : ℕ := 33554432
private def canonPairMask (m : ℕ) : ℕ :=
  match pairs18Masks.find? (fun q ↦ q.2 == m) with | some q => q.1 | none => m
private def firstSideMask (m : ℕ) : Side :=
  (allSidesList.find? fun x ↦ (m &&& sideMask x) == m).getD .L1
private def wordKeyNat (m : ℕ) : ℕ :=
  let c := maskCard m
  if c = 0 then 0 else if c = 1 then keyBase + m else if c = 2 then 2 * keyBase + canonPairMask m
  else if c = 3 then 3 * keyBase + (sideMask (firstSideMask m) ^^^ m) else 4 * keyBase
private def complKeyNat (c : ℕ) : ℕ :=
  let sz := maskCard c
  if sz = 4 then 0 else if sz = 3 then keyBase + (sideMask (firstSideMask c) ^^^ c)
  else if sz = 2 then 2 * keyBase + canonPairMask (sideMask (firstSideMask c) ^^^ c)
  else if sz = 1 then 3 * keyBase + c else 4 * keyBase
private def flipKeyNat (k : ℕ) : ℕ :=
  let sz := k / keyBase; let pay := k % keyBase
  if sz = 0 then 4 * keyBase else if sz = 4 then 0
  else if sz = 1 then 3 * keyBase + pay else if sz = 3 then keyBase + pay
  else 2 * keyBase + canonPairMask (sideMask (firstSideMask pay) ^^^ pay)
private theorem check_sidePow_keys : (allSidesList.all fun x ↦ (sideSubMasks x).all fun m ↦
    (complKeyNat (sideMask x ^^^ m) == wordKeyNat m) &&
    (wordKeyNat (sideMask x ^^^ m) == flipKeyNat (wordKeyNat m))) = true := by decide
private theorem sidePow_keys_spec {x : Side} {w : Finset Letter} (hw : w ⊆ sideSet x) :
    complKeyNat (sideMask x ^^^ letterMask w) = wordKeyNat (letterMask w) ∧
    wordKeyNat (sideMask x ^^^ letterMask w) = flipKeyNat (wordKeyNat (letterMask w)) := by
  simpa [Bool.and_eq_true, beq_iff_eq] using List.all_eq_true.mp (List.all_eq_true.mp
    check_sidePow_keys x (mem_allSidesList x)) _ (mem_sideSubMasks_iff.mpr hw)
private theorem check_wordsMaskList_spec : ((List.range 17).all fun r ↦ (wordBucket r).all fun m ↦
      let k := wordKeyNat m; let sz := k / keyBase; let pay := k % keyBase
      decide (k < 5 * keyBase ∧ maskCard m = sz ∧ canonPairMask m < keyBase) &&
      if sz = 0 then m == 0 else if sz = 1 then m == pay
      else if sz = 2 then (m == pay) || decide ((pay, m) ∈ pairs18Masks)
      else if sz = 3 then allSidesList.any fun x ↦
        ((m &&& sideMask x) == m) && ((sideMask x ^^^ m) == pay)
      else (sz == 4) && allSidesList.any fun x ↦ m == sideMask x) = true := by decide
private theorem wordsMaskList_spec {m : ℕ} (hm : m ∈ wordsMaskList) :
    let k := wordKeyNat m; let sz := k / keyBase; let pay := k % keyBase
    (k < 5 * keyBase ∧ maskCard m = sz ∧ canonPairMask m < keyBase) ∧
    (if sz = 0 then m = 0 else if sz = 1 then m = pay
      else if sz = 2 then m = pay ∨ (pay, m) ∈ pairs18Masks
      else if sz = 3 then ∃ x ∈ allSidesList, (m &&& sideMask x) = m ∧ (sideMask x ^^^ m) = pay
      else sz = 4 ∧ ∃ x ∈ allSidesList, m = sideMask x) := by
  rcases List.mem_flatMap.mp hm with ⟨r, hr, hmr⟩
  have h := (Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp (List.all_eq_true.mp check_wordsMaskList_spec r hr) m hmr)
  refine ⟨of_decide_eq_true h.1, ?_⟩; have h2 := h.2; split_ifs at h2 ⊢ <;> simpa using h2
private theorem check_pairs18 : (pairs18Masks.all fun q ↦ allSidesList.any (fun x ↦
    ((q.1 &&& sideMask x) == q.1) && allSidesList.any fun y ↦
      ((q.2 &&& sideMask y) == q.2) && ((sideMask x ^^^ q.1) == (sideMask y ^^^ q.2))) &&
    pairs18Masks.all (fun q' ↦ (q == q') || decide (q.1 ≠ q'.1))) = true := by decide
private theorem cong_of_pairs18Masks {u v : Word}
    (h : (letterMask u.1, letterMask v.1) ∈ pairs18Masks) : Cong u v := by
  rcases List.any_eq_true.mp ((Bool.and_eq_true _ _).mp
    (List.all_eq_true.mp check_pairs18 _ h)).1 with ⟨x, _, hx⟩
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hx
  rcases hx with ⟨hxq, y, _, hyq, hdiff⟩
  have hux := subset_sideSet_iff_mask.mpr hxq; have hvy := subset_sideSet_iff_mask.mpr hyq
  exact ⟨x, y, hux, hvy, letterMask_injective <| by
    simp [sideCompl_def, letterMask_sdiff hux, letterMask_sdiff hvy, letterMask_sideSet, hdiff]⟩
private theorem pairs18Masks_left_unique {p a b : ℕ}
    (ha : (p, a) ∈ pairs18Masks) (hb : (p, b) ∈ pairs18Masks) : a = b :=
  let h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp check_pairs18 (p, a) ha)
  ((Bool.or_eq_true _ _).mp (List.all_eq_true.mp h.2 (p, b) hb)).elim
    (congrArg Prod.snd ∘ beq_iff_eq.mp) fun n ↦ absurd rfl (of_decide_eq_true n)
private theorem wordKeyNat_singleton (a : Letter) :
    wordKeyNat (letterMask {a}) = keyBase + letterMask {a} := by cases a <;> decide
private theorem wordKeyNat_two {m : ℕ} (hm : maskCard m = 2) :
    wordKeyNat m = 2 * keyBase + canonPairMask m := by simp [wordKeyNat, hm]
private theorem cong_of_eq (u : Word) : Cong u u := let ⟨x, hx⟩ := u.2; ⟨x, x, hx, hx, rfl⟩
private theorem cong_symm_aux {u v : Word} (h : Cong u v) : Cong v u :=
  let ⟨x, y, hx, hy, hxy⟩ := h; ⟨y, x, hy, hx, hxy.symm⟩
private theorem cong_iff_wordKey (u v : Word) :
    Cong u v ↔ wordKeyNat (letterMask u.1) = wordKeyNat (letterMask v.1) := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩; rw [sideCompl_def, sideCompl_def] at hxy
    rw [← (sidePow_keys_spec hx).1, ← (sidePow_keys_spec hy).1, ← letterMask_sideSet x,
      ← letterMask_sideSet y, ← letterMask_sdiff hx, ← letterMask_sdiff hy, hxy]
  · intro hk
    have hsu0 := wordsMaskList_spec ((mem_wordsMaskList_iff u.1).mpr u.2)
    have hsu := hsu0.2; have hsv := (wordsMaskList_spec ((mem_wordsMaskList_iff v.1).mpr v.2)).2
    rw [← hk] at hsv
    have eqv {a b : Word} (h : letterMask a.1 = letterMask b.1) : Cong a b := by
      rw [Subtype.ext (letterMask_injective h)]; exact cong_of_eq b
    have hsz : wordKeyNat (letterMask u.1) / keyBase < 5 :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hsu0.1.1 (Nat.mul_comm _ _))
    generalize wordKeyNat (letterMask u.1) / keyBase = d at hsz hsu hsv
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp only [↓reduceIte] at hsu hsv <;>
      try exact eqv (hsu.trans hsv.symm)
    · rcases hsu with hup | hpu <;> rcases hsv with hvp | hpv <;> [exact eqv (hup.trans hvp.symm);
        exact cong_of_pairs18Masks (hup ▸ hpv);
        exact cong_symm_aux (cong_of_pairs18Masks (hvp ▸ hpu));
        exact eqv (pairs18Masks_left_unique hpu hpv)]
    · rcases hsu with ⟨x, _, hxs, hxu2⟩; rcases hsv with ⟨y, _, hys, hyv2⟩
      have hux := subset_sideSet_iff_mask.mpr hxs; have hvy := subset_sideSet_iff_mask.mpr hys
      exact ⟨x, y, hux, hvy, letterMask_injective <| by
        simp [sideCompl_def, letterMask_sdiff hux, letterMask_sdiff hvy, letterMask_sideSet,
          hxu2, hyv2]⟩
    · rcases hsu.2 with ⟨x, _, hux⟩; rcases hsv.2 with ⟨y, _, hvy⟩
      have hx := letterMask_injective (hux.trans (letterMask_sideSet x).symm)
      have hy := letterMask_injective (hvy.trans (letterMask_sideSet y).symm)
      exact ⟨x, y, hx ▸ Finset.Subset.rfl, hy ▸ Finset.Subset.rfl, by simp [hx, hy]⟩
private theorem side_filter_card (p : Side → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (allSidesList.filter fun x ↦ decide (p x)).length := by
  rw [← List.toFinset_card_of_nodup (allSidesList_nodup.filter _)]
  congr 1; ext x; simp [mem_allSidesList x]

/-- Every letter of $\Lambda$ lies on exactly $4$ sides. -/
theorem card_sides_containing (a : Letter) :
    (Finset.univ.filter fun x : Side ↦ a ∈ sideSet x).card = 4 := by
  rw [side_filter_card]; cases a <;> decide

/-- Distinct sides meet in $0$, $1$, or $2$ letters. -/
theorem card_inter_sides_mem {x y : Side} (h : x ≠ y) :
    (sideSet x ∩ sideSet y).card ∈ ({0, 1, 2} : Finset ℕ) := by
  have hc : (allSidesList.all fun a ↦ allSidesList.all fun b ↦
      (a == b) || decide (maskCard (sideMask a &&& sideMask b) ∈ [0, 1, 2])) = true := by decide
  have hxy := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp (List.all_eq_true.mp hc x
    (mem_allSidesList x)) y (mem_allSidesList y))
  rw [← maskCard_eq_card, letterMask_inter, letterMask_sideSet, letterMask_sideSet]
  simpa using of_decide_eq_true (hxy.resolve_left (by simp [h]))

/-- Every one-letter word is congruent only to itself. -/
theorem cong_singleton_iff {a b : Letter} (u v : Word) (hu : u.1 = {a}) (hv : v.1 = {b}) :
    Cong u v ↔ a = b := by
  rw [cong_iff_wordKey, hu, hv, wordKeyNat_singleton, wordKeyNat_singleton]
  exact ⟨fun h ↦ Finset.singleton_injective (letterMask_injective (by omega)), (· ▸ rfl)⟩

/-- Two $3$-letter words are congruent iff they are complements of the same singleton `{a}` on
sides containing `a`. -/
theorem cong_three_letter_iff (u v : Word) (hu : u.1.card = 3) (hv : v.1.card = 3) :
    Cong u v ↔ ∃ a : Letter, ∃ x y : Side,
      a ∈ sideSet x ∧ a ∈ sideSet y ∧ u.1 = sideSet x \ {a} ∧ v.1 = sideSet y \ {a} := by
  constructor
  · intro h; rw [cong_iff_wordKey] at h
    have side3 {w : Word} (hw : w.1.card = 3) : ∃ x, w.1 ⊆ sideSet x ∧
        sideMask x ^^^ letterMask w.1 = wordKeyNat (letterMask w.1) % keyBase := by
      have hs := wordsMaskList_spec ((mem_wordsMaskList_iff w.1).mpr w.2)
      rcases (by simpa [hs.1.2.1.symm.trans ((maskCard_eq_card w.1).trans hw)] using hs.2)
        with ⟨x, _, hxs, hxu⟩; exact ⟨x, subset_sideSet_iff_mask.mpr hxs, hxu⟩
    rcases side3 hu with ⟨x, hux, hxu⟩; rcases side3 hv with ⟨y, hvy, hyv⟩
    rcases Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hux, side_card x, hu] :
      (sideSet x \ u.1).card = 1) with ⟨a, ha⟩
    have hyeq : sideSet y \ v.1 = {a} := letterMask_injective <| by
      rw [letterMask_sdiff hvy, letterMask_sideSet, hyv, ← h, ← hxu,
        ← letterMask_sideSet x, ← letterMask_sdiff hux, ha]
    exact ⟨a, x, y, (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1,
      (Finset.mem_sdiff.mp (hyeq ▸ Finset.mem_singleton_self a)).1,
      (ha ▸ Finset.sdiff_sdiff_eq_self hux).symm, (hyeq ▸ Finset.sdiff_sdiff_eq_self hvy).symm⟩
  · rintro ⟨a, x, y, hax, hay, hu', hv'⟩
    refine ⟨x, y, hu' ▸ Finset.sdiff_subset, hv' ▸ Finset.sdiff_subset, ?_⟩
    simp [hu', hv', Finset.sdiff_sdiff_eq_self (Finset.singleton_subset_iff.mpr hax),
      Finset.sdiff_sdiff_eq_self (Finset.singleton_subset_iff.mpr hay)]

/-- Two $2$-letter words are congruent iff they are equal or form one of the $18$ pairs in
`pairs18`. -/
theorem cong_two_letter_iff (u v : Word) (hu : u.1.card = 2) (hv : v.1.card = 2) :
    Cong u v ↔ u.1 = v.1 ∨ (u.1, v.1) ∈ pairs18 ∨ (v.1, u.1) ∈ pairs18 := by
  simp only [mem_pairs18_iff_mask]; constructor
  · intro h
    have h2 {w : Word} (hw : w.1.card = 2) : maskCard (letterMask w.1) = 2 ∧
        (let p := canonPairMask (letterMask w.1)
         letterMask w.1 = p ∨ (p, letterMask w.1) ∈ pairs18Masks) := by
      have hs := wordsMaskList_spec ((mem_wordsMaskList_iff w.1).mpr w.2)
      have hm : maskCard (letterMask w.1) = 2 := (maskCard_eq_card w.1).trans hw
      have hr : wordKeyNat (letterMask w.1) % keyBase = canonPairMask (letterMask w.1) := by
        rw [wordKeyNat_two hm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs.1.2.2]
      exact ⟨hm, by simpa [hs.1.2.1.symm.trans hm, hr] using hs.2⟩
    rcases h2 hu with ⟨hmu, h1⟩; rcases h2 hv with ⟨hmv, h2'⟩
    rw [cong_iff_wordKey, wordKeyNat_two hmu, wordKeyNat_two hmv] at h
    have hcanon : canonPairMask (letterMask u.1) = canonPairMask (letterMask v.1) := by omega
    rw [hcanon] at h1
    rcases h1 with hup | hpu' <;> rcases h2' with hvp | hpv' <;>
      [exact Or.inl (letterMask_injective (hup.trans hvp.symm));
       exact Or.inr (Or.inl (hup ▸ hpv')); exact Or.inr (Or.inr (hvp ▸ hpu'));
       exact Or.inl (letterMask_injective (pairs18Masks_left_unique hpu' hpv'))]
  · rintro (huv | hp | hp)
    · rw [Subtype.ext huv]; exact cong_of_eq v
    · exact cong_of_pairs18Masks hp
    · exact cong_symm_aux (cong_of_pairs18Masks hp)

private def maskWord (m : ℕ) (hm : m ∈ wordsMaskList) : Word := ⟨maskLetters m,
  (mem_wordsMaskList_iff _).mp ((letterMask_maskLetters (wordsMaskList_lt hm)).symm ▸ hm)⟩
private theorem word_filter_card_list {p : Word → Prop} [DecidablePred p] (q : ℕ → Bool)
    (hq : ∀ w : Word, p w ↔ q (letterMask w.1) = true) : (Finset.univ.filter p).card =
    (wordsMaskList.filter q).length := filter_card_eq_list wordsMaskList_nodup
  (fun w : Word ↦ letterMask w.1) (fun _ _ h ↦ Subtype.ext (letterMask_injective h)) maskWord
  (fun m hm ↦ letterMask_maskLetters (wordsMaskList_lt hm)) q
  fun w ↦ by simp [(mem_wordsMaskList_iff w.1).mpr w.2, hq w]

/-- Decidability of word congruence `Cong`. -/
def decCong (u v : Word) : Decidable (Cong u v) := decidable_of_iff
  (wordKeyNat (letterMask u.1) = wordKeyNat (letterMask v.1)) (cong_iff_wordKey u v).symm
instance instDecidableRelCong : DecidableRel Cong := decCong

/-! ### Equivalence classes, $\mathcal{V}_{140}$, and size/class profile -/

/-- The empty word $\emptyset \in \mathcal{W}$. -/
@[expose] def emptyWord : Word := ⟨∅, .L1, Finset.empty_subset _⟩
/-- The full $4$-letter word of a side $x \in \mathcal{S}$. -/
@[expose] def fullWord (x : Side) : Word := ⟨sideSet x, x, Finset.Subset.rfl⟩
/-- The singleton word $\{a\} \in \mathcal{W}$ for a letter $a \in \Lambda$. -/
@[expose] def singletonWord (a : Letter) : Word := ⟨{a},
  let ⟨x, hx⟩ := Finset.card_pos.mp (card_sides_containing a ▸ (by decide : 0 < 4))
  ⟨x, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hx).2⟩⟩

@[simp] theorem emptyWord_val : emptyWord.1 = ∅ := rfl
@[simp] theorem fullWord_val (x : Side) : (fullWord x).1 = sideSet x := rfl
@[simp] theorem singletonWord_val (a : Letter) : (singletonWord a).1 = {a} := rfl

/-- Word congruence $\approx$ is an equivalence relation on $\mathcal{W}$. -/
theorem congEquivalence : Equivalence Cong where
  refl := cong_of_eq; symm := cong_symm_aux
  trans {u v w} huv hvw := by rw [cong_iff_wordKey] at huv hvw ⊢; exact huv.trans hvw

/-- Setoid on `Word` induced by word congruence. -/
@[expose] def congSetoid : Setoid Word := ⟨Cong, congEquivalence⟩
instance instSetoidWord : Setoid Word := congSetoid
/-- The $140$-element quotient $\mathcal{V}_{140} = \mathcal{W} / {\approx}$. -/
@[expose, reducible] def V140 : Type := Quotient congSetoid
theorem v140_mk_eq_iff {u v : Word} : (⟦u⟧ : V140) = ⟦v⟧ ↔ Cong u v := Quotient.eq

private def sideKeysNat (x : Side) : List ℕ := (sideSubMasks x).map wordKeyNat
private def wordKeyBuckets : List (List ℕ) :=
  (List.range 17).map fun r ↦ (wordBucket r).map wordKeyNat
private def keyModBucket (r : ℕ) : List ℕ := wordKeyBuckets.flatMap (·.filter (· % 17 == r))
private def keyBucket (r : ℕ) : List ℕ := (keyModBucket r).dedup
private def validKeyNats : List ℕ := (List.range 17).flatMap keyBucket
private def keyFiberCount (k : ℕ) : ℕ := ((keyModBucket (k % 17)).filter (· == k)).length
private theorem validKeyNats_length : validKeyNats.length = 140 := List.length_flatMap.trans
  (by decide : ((List.range 17).map fun r ↦ (keyBucket r).length).sum = 140)
private theorem keyBucket_mod {r k : ℕ} (hk : k ∈ keyBucket r) : k % 17 = r := by
  simp only [keyBucket, keyModBucket, List.mem_dedup, List.mem_flatMap, List.mem_filter,
    beq_iff_eq] at hk; exact hk.choose_spec.2.2
private theorem validKeyNats_nodup : validKeyNats.Nodup :=
  nodup_bucket_flatten keyBucket (fun _ _ ↦ keyBucket_mod)
    (fun _ ↦ List.nodup_dedup _) List.nodup_range
private def v140KeyNat : V140 → ℕ := Quotient.lift (fun w : Word ↦ wordKeyNat (letterMask w.1))
  fun _ _ h ↦ (cong_iff_wordKey _ _).mp h
private theorem v140KeyNat_mk (w : Word) : v140KeyNat ⟦w⟧ = wordKeyNat (letterMask w.1) := rfl
private theorem v140KeyNat_injective : Function.Injective v140KeyNat := fun u v h ↦ by
  induction u using Quotient.ind; induction v using Quotient.ind
  exact Quotient.sound ((cong_iff_wordKey _ _).mpr h)
private theorem mem_sideKeysNat_iff {x : Side} {k : ℕ} :
    k ∈ sideKeysNat x ↔ ∃ w : Word, w.1 ⊆ sideSet x ∧ v140KeyNat ⟦w⟧ = k := by
  simp only [sideKeysNat, List.mem_map]
  refine ⟨fun ⟨m, hm, hmk⟩ ↦ ?_, fun ⟨w, hw, hk⟩ ↦
    ⟨letterMask w.1, mem_sideSubMasks_iff.mpr hw, by rw [← v140KeyNat_mk, hk]⟩⟩
  have ⟨hmlt, _⟩ := sideSubMask_spec hm
  have hsub : maskLetters m ⊆ sideSet x := by
    rwa [letterMask_subset_iff, letterMask_maskLetters hmlt, letterMask_sideSet]
  exact ⟨⟨maskLetters m, x, hsub⟩, hsub, by rw [v140KeyNat_mk, letterMask_maskLetters hmlt, hmk]⟩
private theorem mem_validKeyNats_iff (k : ℕ) :
    k ∈ validKeyNats ↔ ∃ v : V140, v140KeyNat v = k := by
  simp only [validKeyNats, keyBucket, keyModBucket, wordKeyBuckets, List.mem_flatMap,
    List.mem_dedup, List.mem_filter, List.mem_range, beq_iff_eq]
  refine ⟨fun ⟨_, _, _, hrl, hk, _⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · rcases List.mem_map.mp hrl with ⟨r, hr, rfl⟩; rcases List.mem_map.mp hk with ⟨m, hm, hmk⟩
    have hwm := List.mem_flatMap.mpr ⟨r, hr, hm⟩
    exact ⟨⟦maskWord m hwm⟧, (congrArg wordKeyNat
      (letterMask_maskLetters (wordsMaskList_lt hwm))).trans hmk⟩
  · induction v using Quotient.ind with | _ w =>
    rcases List.mem_flatMap.mp ((mem_wordsMaskList_iff w.1).mpr w.2) with ⟨r, hr, hmr⟩
    exact ⟨k % 17, Nat.mod_lt _ (by decide), _, List.mem_map.mpr ⟨r, hr, rfl⟩,
      List.mem_map.mpr ⟨letterMask w.1, hmr, hv⟩, rfl⟩
private def keyRepWord (k : ℕ) : Word :=
  match wordsMaskList.find? (wordKeyNat · == k) with
  | some m => if hm : m ∈ wordsMaskList then maskWord m hm else emptyWord
  | none => emptyWord
private theorem v140KeyNat_keyRepWord {k : ℕ} (hk : k ∈ validKeyNats) :
    v140KeyNat ⟦keyRepWord k⟧ = k := by
  rcases (mem_validKeyNats_iff k).mp hk with ⟨v, hv⟩
  induction v using Quotient.ind with | _ w =>
  cases hf : wordsMaskList.find? (wordKeyNat · == k) with
  | none => rw [v140KeyNat_mk] at hv; exact absurd (beq_iff_eq.mpr hv) (
      List.find?_eq_none.mp hf _ ((mem_wordsMaskList_iff w.1).mpr w.2))
  | some m =>
    have hm := List.mem_of_find?_eq_some hf
    simp only [keyRepWord, hf, dite_eq_left hm, v140KeyNat_mk, maskWord,
      letterMask_maskLetters (wordsMaskList_lt hm),
      beq_iff_eq.mp (List.find?_some (p := fun m ↦ wordKeyNat m == k) hf)]

/-- Canonical bijection between $\mathcal{V}_{140}$ and `Fin 140`. -/
def v140FinEquiv : V140 ≃ Fin 140 where
  toFun v := ⟨validKeyNats.idxOf (v140KeyNat v), validKeyNats_length ▸
    List.idxOf_lt_length_iff.mpr ((mem_validKeyNats_iff _).mpr ⟨v, rfl⟩)⟩
  invFun i := ⟦keyRepWord (validKeyNats[i.1]'(validKeyNats_length.symm ▸ i.2))⟧
  left_inv v := v140KeyNat_injective
    (by rw [v140KeyNat_keyRepWord (List.getElem_mem _), List.getElem_idxOf])
  right_inv i := Fin.ext (by
    have hi : i.1 < validKeyNats.length := validKeyNats_length.symm ▸ i.2
    have hk := List.getElem_mem hi; dsimp only; rw [v140KeyNat_keyRepWord hk]
    exact (validKeyNats_nodup.getElem_inj (hi := List.idxOf_lt_length_iff.mpr hk)
      (hj := hi)).mp (List.getElem_idxOf _))

/-- Decidable equality on $\mathcal{V}_{140}$ via canonical keys. -/
def decEqV140 (u v : V140) : Decidable (u = v) :=
  decidable_of_iff (v140KeyNat u = v140KeyNat v) v140KeyNat_injective.eq_iff
instance instDecidableEqV140 : DecidableEq V140 := decEqV140
instance instFintypeV140 : Fintype V140 := Fintype.ofEquiv (Fin 140) v140FinEquiv.symm
/-- The partial Boolean algebra $\mathcal{V}_{140}$ has exactly $140$ vertices. -/
theorem v140_card : Fintype.card V140 = 140 :=
  (Fintype.card_congr v140FinEquiv).trans (Fintype.card_fin 140)

private theorem cong_card_eq {u v : Word} (h : Cong u v) : u.1.card = v.1.card := by
  rw [cong_iff_wordKey] at h
  rw [← maskCard_eq_card u.1, ← maskCard_eq_card v.1,
    (wordsMaskList_spec ((mem_wordsMaskList_iff u.1).mpr u.2)).1.2.1,
    (wordsMaskList_spec ((mem_wordsMaskList_iff v.1).mpr v.2)).1.2.1, h]

/-- Word cardinality invariant of a vertex in $\mathcal{V}_{140}$. -/
def v140Size : V140 → ℕ := Quotient.lift (fun w : Word ↦ w.1.card) fun _ _ h ↦ cong_card_eq h
@[simp] theorem v140Size_mk (w : Word) : v140Size ⟦w⟧ = w.1.card := by
  rw [v140Size, Quotient.lift_mk]
private theorem v140Size_eq_keyDiv (v : V140) : v140Size v = v140KeyNat v / keyBase :=
  Quotient.inductionOn v fun w ↦ by rw [v140Size_mk, v140KeyNat_mk, ← maskCard_eq_card w.1,
    (wordsMaskList_spec ((mem_wordsMaskList_iff w.1).mpr w.2)).1.2.1]
private theorem v140_filter_card_list {p : V140 → Prop} [DecidablePred p] (q : ℕ → Bool)
    (hq : ∀ v : V140, p v ↔ q (v140KeyNat v) = true) : (Finset.univ.filter p).card =
    (validKeyNats.filter q).length := filter_card_eq_list validKeyNats_nodup v140KeyNat
  v140KeyNat_injective (fun k _ ↦ ⟦keyRepWord k⟧) (fun _ ↦ v140KeyNat_keyRepWord) q
  fun v ↦ by simp [(mem_validKeyNats_iff _).mpr ⟨v, rfl⟩, hq v]
private theorem profile5_of_eq {f : ℕ → ℕ} {a b c d e : ℕ}
    (h : [0, 1, 2, 3, 4].map f = [a, b, c, d, e]) :
    f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d ∧ f 4 = e := by
  simpa only [List.map_cons, List.map_nil, List.cons.injEq, and_true] using h
private theorem check_word_sizes : ([0, 1, 2, 3, 4].map fun s ↦
    ((List.range 17).map fun r ↦ ((wordBucket r).filter (maskCard · == s)).length).sum) =
  [1, 24, 108, 96, 24] := by decide

/-- Word counts by cardinality: $1, 24, 108, 96, 24$. -/
theorem word_size_profile :
    (Finset.univ.filter fun w : Word ↦ w.1.card = 0).card = 1 ∧
    (Finset.univ.filter fun w : Word ↦ w.1.card = 1).card = 24 ∧
    (Finset.univ.filter fun w : Word ↦ w.1.card = 2).card = 108 ∧
    (Finset.univ.filter fun w : Word ↦ w.1.card = 3).card = 96 ∧
    (Finset.univ.filter fun w : Word ↦ w.1.card = 4).card = 24 :=
  profile5_of_eq (f := fun s ↦ (Finset.univ.filter fun w : Word ↦ w.1.card = s).card) <|
    (List.map_congr_left fun s _ ↦ by
      rw [word_filter_card_list (maskCard · == s) (fun w ↦ by simp [maskCard_eq_card]),
        wordsMaskList, List.filter_flatMap, List.length_flatMap]).trans check_word_sizes

/-- There are $108$ distinct two-letter words. -/
theorem two_letter_words_card :
    (Finset.univ.filter fun w : Word ↦ w.1.card = 2).card = 108 := word_size_profile.2.2.1

private theorem check_v140_sizes : ([0, 1, 2, 3, 4].map fun s ↦
    ((List.range 17).map fun r ↦ ((keyBucket r).filter (· / keyBase == s)).length).sum) =
  [1, 24, 90, 24, 1] := by decide

/-- Vertex counts by word size in $\mathcal{V}_{140}$: $1, 24, 90, 24, 1$. -/
theorem v140_size_profile :
    (Finset.univ.filter fun v : V140 ↦ v140Size v = 0).card = 1 ∧
    (Finset.univ.filter fun v : V140 ↦ v140Size v = 1).card = 24 ∧
    (Finset.univ.filter fun v : V140 ↦ v140Size v = 2).card = 90 ∧
    (Finset.univ.filter fun v : V140 ↦ v140Size v = 3).card = 24 ∧
    (Finset.univ.filter fun v : V140 ↦ v140Size v = 4).card = 1 :=
  profile5_of_eq (f := fun s ↦ (Finset.univ.filter fun v : V140 ↦ v140Size v = s).card) <|
    (List.map_congr_left fun s _ ↦ by
      rw [v140_filter_card_list (· / keyBase == s) (fun v ↦ by simp [v140Size_eq_keyDiv]),
        validKeyNats, List.filter_flatMap, List.length_flatMap]).trans check_v140_sizes

private theorem fiber_card_eq_keyFiberCount (v : V140) :
    (Finset.univ.filter fun w : Word ↦ (⟦w⟧ : V140) = v).card = keyFiberCount (v140KeyNat v) := by
  rw [word_filter_card_list (wordKeyNat · == v140KeyNat v) (fun w ↦ by
    rw [← v140KeyNat_mk w, beq_iff_eq, v140KeyNat_injective.eq_iff]), wordsMaskList,
    List.filter_flatMap, List.length_flatMap, keyFiberCount, keyModBucket, List.filter_flatMap,
    List.length_flatMap]
  simp only [wordKeyBuckets, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r _ ↦ ?_)
  dsimp only [Function.comp_def]; rw [List.filter_filter, List.filter_map, List.length_map]
  exact congrArg List.length (List.filter_congr fun _ _ ↦ by
    simp only [Function.comp_apply, Bool.eq_self_and, beq_iff_eq]; exact congrArg (· % 17))
private def keyRowOk (mb : List ℕ) (k : ℕ) : Bool :=
  let c := (mb.filter (· == k)).length
  match k / keyBase with
  | 0 | 1 => c == 1 | 2 => (c == 1) || (c == 2) | 3 => c == 4 | _ => c == 24
private def keyRow2Count (c : ℕ) (mb : List ℕ) : ℕ :=
  (mb.dedup.filter fun k ↦ (k / keyBase == 2) && ((mb.filter (· == k)).length == c)).length
private theorem keyRowOk_spec {mb : List ℕ} {k : ℕ} (h : keyRowOk mb k = true) :
    let c := (mb.filter (· == k)).length; let s := k / keyBase
    (s = 0 → c = 1) ∧ (s = 1 → c = 1) ∧ (s = 2 → c = 1 ∨ c = 2) ∧
    (s = 3 → c = 4) ∧ (s = 4 → c = 24) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hs <;> simpa [keyRowOk, hs] using h
private theorem check_key_fibers :
    ((List.range 17).all fun r ↦ (keyModBucket r).dedup.all (keyRowOk (keyModBucket r))) &&
    (((List.range 17).map fun r ↦ keyRow2Count 2 (keyModBucket r)).sum == 18) &&
    (((List.range 17).map fun r ↦ keyRow2Count 1 (keyModBucket r)).sum == 72) = true := by decide

/-- Congruence class fiber sizes by word cardinality, plus the exact $18$ size-$2$ and $72$
size-$1$ two-letter classes. -/
theorem v140_class_fiber_profile :
    (∀ v : V140, let c := (Finset.univ.filter fun w : Word ↦ (⟦w⟧ : V140) = v).card
      (v140Size v = 0 → c = 1) ∧ (v140Size v = 1 → c = 1) ∧
      (v140Size v = 2 → c = 1 ∨ c = 2) ∧ (v140Size v = 3 → c = 4) ∧
      (v140Size v = 4 → c = 24)) ∧
    (Finset.univ.filter fun v : V140 ↦ v140Size v = 2 ∧
      (Finset.univ.filter fun w : Word ↦ (⟦w⟧ : V140) = v).card = 2).card = 18 ∧
    (Finset.univ.filter fun v : V140 ↦ v140Size v = 2 ∧
      (Finset.univ.filter fun w : Word ↦ (⟦w⟧ : V140) = v).card = 1).card = 72 := by
  have h12 := (Bool.and_eq_true _ _).mp check_key_fibers
  have h1 := (Bool.and_eq_true _ _).mp h12.1
  have hcnt (c : ℕ) : (Finset.univ.filter fun v : V140 ↦ v140Size v = 2 ∧
      (Finset.univ.filter fun w : Word ↦ (⟦w⟧ : V140) = v).card = c).card =
      ((List.range 17).map fun r ↦ keyRow2Count c (keyModBucket r)).sum := by
    rw [v140_filter_card_list (fun k ↦ (k / keyBase == 2) && (keyFiberCount k == c))
      (fun v ↦ by simp [v140Size_eq_keyDiv, fiber_card_eq_keyFiberCount]),
      validKeyNats, List.filter_flatMap, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun r _ ↦ congrArg List.length
      (List.filter_congr fun k hk ↦ by simp [keyFiberCount, keyBucket_mod hk]))
  refine ⟨fun v ↦ ?_, hcnt 2 ▸ beq_iff_eq.mp h1.2, hcnt 1 ▸ beq_iff_eq.mp h12.2⟩
  rcases List.mem_flatMap.mp ((mem_validKeyNats_iff _).mpr ⟨v, rfl⟩) with ⟨r, hr, hkr⟩
  rw [v140Size_eq_keyDiv, fiber_card_eq_keyFiberCount, keyFiberCount, keyBucket_mod hkr]
  exact keyRowOk_spec (List.all_eq_true.mp (List.all_eq_true.mp h1.1 r hr) _ hkr)

/-- Every $2$-letter congruence class contains at most $2$ words. -/
theorem two_letter_class_card_le_two (v : V140) (hv : v140Size v = 2) :
    (Finset.univ.filter fun w : Word ↦ (⟦w⟧ : V140) = v).card ≤ 2 :=
  ((v140_class_fiber_profile.1 v).2.2.1 hv).elim (fun h ↦ h ▸ Nat.le_succ 1) (·.le)

/-! ### Side blocks, compatibility, order, and well-definedness -/

/-- The side block $\mathcal{B}_x = \{[[w]] : w \subseteq x\}$ associated to side $x$. -/
@[expose] def sideBlock (x : Side) : Set V140 := {v | ∃ w : Word, w.1 ⊆ sideSet x ∧ ⟦w⟧ = v}
theorem mem_sideBlock_iff (x : Side) (v : V140) :
    v ∈ sideBlock x ↔ ∃ w : Word, w.1 ⊆ sideSet x ∧ ⟦w⟧ = v := Iff.rfl

/-- Two vertices are **compatible** if they admit representatives on a common side. -/
@[expose] def v140Compat (u v : V140) : Prop :=
  ∃ x : Side, ∃ wu wv : Word, wu.1 ⊆ sideSet x ∧ wv.1 ⊆ sideSet x ∧ ⟦wu⟧ = u ∧ ⟦wv⟧ = v
theorem v140Compat_iff (u v : V140) :
    v140Compat u v ↔ ∃ x : Side, u ∈ sideBlock x ∧ v ∈ sideBlock x :=
  ⟨fun ⟨x, wu, wv, hx, hy, hu, hv⟩ ↦ ⟨x, ⟨wu, hx, hu⟩, ⟨wv, hy, hv⟩⟩,
   fun ⟨x, ⟨wu, hx, hu⟩, ⟨wv, hy, hv⟩⟩ ↦ ⟨x, wu, wv, hx, hy, hu, hv⟩⟩

/-- The partial order $u \le v$ on $\mathcal{V}_{140}$ induced by inclusion on a common side. -/
@[expose] def v140Le (u v : V140) : Prop :=
  ∃ x : Side, ∃ wu wv : Word, wu.1 ⊆ sideSet x ∧ wv.1 ⊆ sideSet x ∧
    ⟦wu⟧ = u ∧ ⟦wv⟧ = v ∧ wu.1 ⊆ wv.1

private theorem check_sideKeysNat_nodup :
    (allSidesList.all fun x ↦ decide (sideKeysNat x).Nodup) = true := by decide
private theorem sideKey_injOn (x : Side) {m₁ m₂ : ℕ} (h1 : m₁ ∈ sideSubMasks x)
    (h2 : m₂ ∈ sideSubMasks x) (heq : wordKeyNat m₁ = wordKeyNat m₂) : m₁ = m₂ :=
  (List.nodup_map_iff_inj_on (sideSubMasks_nodup x)).mp (of_decide_eq_true
    (List.all_eq_true.mp check_sideKeysNat_nodup x (mem_allSidesList x))) m₁ h1 m₂ h2 heq

/-- Congruence restricted to any fixed side $x$ reduces to equality. -/
theorem sideWord_inj {x : Side} {u v : Word} (hu : u.1 ⊆ sideSet x) (hv : v.1 ⊆ sideSet x)
    (heq : (⟦u⟧ : V140) = ⟦v⟧) : u = v := Subtype.ext <| letterMask_injective <| sideKey_injOn x
  (mem_sideSubMasks_iff.mpr hu) (mem_sideSubMasks_iff.mpr hv) (congrArg v140KeyNat heq)

/-- Orthocomplementation on $\mathcal{V}_{140}$ is independent of representative and side. -/
theorem v140Compl_well_defined {x y : Side} {u₁ u₂ : Word}
    (hx : u₁.1 ⊆ sideSet x) (hy : u₂.1 ⊆ sideSet y) (heq : (⟦u₁⟧ : V140) = ⟦u₂⟧) :
    (⟦⟨sideCompl x u₁.1, x, Finset.sdiff_subset⟩⟧ : V140) =
      ⟦⟨sideCompl y u₂.1, y, Finset.sdiff_subset⟩⟧ := v140KeyNat_injective <| by
  simp only [v140KeyNat_mk, sideCompl_def, letterMask_sdiff hx, letterMask_sdiff hy,
    letterMask_sideSet, (sidePow_keys_spec hx).2, (sidePow_keys_spec hy).2]
  exact congrArg (flipKeyNat ∘ v140KeyNat) heq

private def sideMaskKeyList (x : Side) : List (ℕ × ℕ) :=
  (sideSubMasks x).map fun m ↦ (m, wordKeyNat m)
private def lookupKey (tbl : List (ℕ × ℕ)) (m : ℕ) : Option ℕ :=
  (tbl.find? fun r ↦ r.1 == m).map Prod.snd
private theorem lookupKey_eq_some {x : Side} {w : Finset Letter} (hw : w ⊆ sideSet x) :
    lookupKey (sideMaskKeyList x) (letterMask w) = some (wordKeyNat (letterMask w)) := by
  cases hf : (sideMaskKeyList x).find? fun t ↦ t.1 == letterMask w with
  | none => exact absurd (beq_self_eq_true _) ((List.find?_eq_none.mp hf) _
      (List.mem_map.mpr ⟨_, mem_sideSubMasks_iff.mpr hw, rfl⟩))
  | some _ =>
    rcases List.mem_map.mp (List.mem_of_find?_eq_some hf) with ⟨m, _, rfl⟩
    have hm : m = letterMask w :=
      beq_iff_eq.mp (List.find?_some (p := fun t : ℕ × ℕ ↦ t.1 == letterMask w) hf)
    simp only [lookupKey, hf, Option.map_some, hm]
private def sharedMaskPairs (kx ky : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  kx.filterMap fun p ↦ (ky.find? fun q ↦ q.2 == p.2).map fun q ↦ (p.1, q.1)
private theorem check_shared_ops :
    let tbl := allSidesList.map fun x ↦ (x, sideMaskKeyList x)
    (tbl.all fun px ↦ tbl.all fun py ↦ decide ((sideToFin py.1).1 ≤ (sideToFin px.1).1) ||
      (let sh := sharedMaskPairs px.2 py.2
       sh.all fun p ↦ sh.all fun q ↦
         lookupKey px.2 (p.1 &&& q.1) == lookupKey py.2 (p.2 &&& q.2))) = true := by decide
private theorem mem_sharedMaskPairs {x y : Side} {u₁ u₂ : Word}
    (hx : u₁.1 ⊆ sideSet x) (hy : u₂.1 ⊆ sideSet y) (heq : (⟦u₁⟧ : V140) = ⟦u₂⟧) :
    (letterMask u₁.1, letterMask u₂.1) ∈
      sharedMaskPairs (sideMaskKeyList x) (sideMaskKeyList y) := by
  refine List.mem_filterMap.mpr
    ⟨(_, _), List.mem_map.mpr ⟨_, mem_sideSubMasks_iff.mpr hx, rfl⟩, ?_⟩
  have hkey : wordKeyNat _ = wordKeyNat _ := congrArg v140KeyNat heq
  cases hf : (sideMaskKeyList y).find? (fun q ↦ q.2 == wordKeyNat (letterMask u₁.1)) with
  | none => exact absurd (beq_iff_eq.mpr hkey.symm) ((List.find?_eq_none.mp hf) _
      (List.mem_map.mpr ⟨_, mem_sideSubMasks_iff.mpr hy, rfl⟩))
  | some _ =>
    rcases List.mem_map.mp (List.mem_of_find?_eq_some hf) with ⟨m', hm', rfl⟩
    simp [sideKey_injOn y hm' (mem_sideSubMasks_iff.mpr hy) ((beq_iff_eq.mp (List.find?_some
      (p := fun q : ℕ × ℕ ↦ q.2 == wordKeyNat (letterMask u₁.1)) hf)).trans hkey)]

/-- Meet on $\mathcal{V}_{140}$ is independent of representative and common side. -/
theorem v140Inf_well_defined {x y : Side} {u₁ v₁ u₂ v₂ : Word}
    (hux : u₁.1 ⊆ sideSet x) (hvx : v₁.1 ⊆ sideSet x)
    (huy : u₂.1 ⊆ sideSet y) (hvy : v₂.1 ⊆ sideSet y)
    (hu : (⟦u₁⟧ : V140) = ⟦u₂⟧) (hv : (⟦v₁⟧ : V140) = ⟦v₂⟧) :
    (⟦⟨u₁.1 ∩ v₁.1, x, Finset.inter_subset_left.trans hux⟩⟧ : V140) =
      ⟦⟨u₂.1 ∩ v₂.1, y, Finset.inter_subset_left.trans huy⟩⟧ := by
  have aux {a b : Side} {p₁ q₁ p₂ q₂ : Word} (hlt : (sideToFin a).1 < (sideToFin b).1)
      (hpa : p₁.1 ⊆ sideSet a) (hqa : q₁.1 ⊆ sideSet a) (hpb : p₂.1 ⊆ sideSet b)
      (hqb : q₂.1 ⊆ sideSet b) (hp : (⟦p₁⟧ : V140) = ⟦p₂⟧) (hq : (⟦q₁⟧ : V140) = ⟦q₂⟧) :
      (⟦⟨p₁.1 ∩ q₁.1, a, Finset.inter_subset_left.trans hpa⟩⟧ : V140) =
        ⟦⟨p₂.1 ∩ q₂.1, b, Finset.inter_subset_left.trans hpb⟩⟧ := by
    apply v140KeyNat_injective; simp only [v140KeyNat_mk]
    have hc := List.all_eq_true.mp (List.all_eq_true.mp check_shared_ops
      (a, sideMaskKeyList a) (List.mem_map.mpr ⟨a, mem_allSidesList a, rfl⟩))
      (b, sideMaskKeyList b) (List.mem_map.mpr ⟨b, mem_allSidesList b, rfl⟩)
    simp only [Nat.not_le_of_gt hlt, decide_false, Bool.false_or, List.all_eq_true,
      beq_iff_eq] at hc
    have h2 := hc _ (mem_sharedMaskPairs hpa hpb hp) _ (mem_sharedMaskPairs hqa hqb hq)
    rw [← letterMask_inter, ← letterMask_inter,
      lookupKey_eq_some (Finset.inter_subset_left.trans hpa),
      lookupKey_eq_some (Finset.inter_subset_left.trans hpb)] at h2
    exact Option.some.inj h2
  rcases Nat.lt_trichotomy (sideToFin x).1 (sideToFin y).1 with hlt | heq | hgt
  · exact aux hlt hux hvx huy hvy hu hv
  · obtain rfl : x = y := Side.finEquiv.injective (Fin.ext heq)
    obtain rfl := sideWord_inj hux huy hu; obtain rfl := sideWord_inj hvx hvy hv; rfl
  · exact (aux hgt huy hvy hux hvx hu.symm hv.symm).symm

/-- Join on $\mathcal{V}_{140}$ is independent of representative and common side. -/
theorem v140Sup_well_defined {x y : Side} {u₁ v₁ u₂ v₂ : Word}
    (hux : u₁.1 ⊆ sideSet x) (hvx : v₁.1 ⊆ sideSet x)
    (huy : u₂.1 ⊆ sideSet y) (hvy : v₂.1 ⊆ sideSet y)
    (hu : (⟦u₁⟧ : V140) = ⟦u₂⟧) (hv : (⟦v₁⟧ : V140) = ⟦v₂⟧) :
    (⟦⟨u₁.1 ∪ v₁.1, x, Finset.union_subset hux hvx⟩⟧ : V140) =
      ⟦⟨u₂.1 ∪ v₂.1, y, Finset.union_subset huy hvy⟩⟧ := by
  have dM {z : Side} {a b : Finset Letter} (ha : a ⊆ sideSet z) (hb : b ⊆ sideSet z) :
      sideCompl z (sideCompl z a ∩ sideCompl z b) = a ∪ b := by
    ext l; have := @ha l; have := @hb l; simp [sideCompl_def]; tauto
  simpa only [dM hux hvx, dM huy hvy] using v140Compl_well_defined (x := x) (y := y)
    (Finset.inter_subset_left.trans Finset.sdiff_subset)
    (Finset.inter_subset_left.trans Finset.sdiff_subset)
    (v140Inf_well_defined Finset.sdiff_subset Finset.sdiff_subset Finset.sdiff_subset
      Finset.sdiff_subset (v140Compl_well_defined hux huy hu) (v140Compl_well_defined hvx hvy hv))

/-- Inclusion order on $\mathcal{V}_{140}$ is independent of representative and common side. -/
theorem v140Le_well_defined {x y : Side} {u₁ v₁ u₂ v₂ : Word}
    (hux : u₁.1 ⊆ sideSet x) (hvx : v₁.1 ⊆ sideSet x)
    (huy : u₂.1 ⊆ sideSet y) (hvy : v₂.1 ⊆ sideSet y)
    (hu : (⟦u₁⟧ : V140) = ⟦u₂⟧) (hv : (⟦v₁⟧ : V140) = ⟦v₂⟧) : u₁.1 ⊆ v₁.1 ↔ u₂.1 ⊆ v₂.1 := by
  have hinf := v140Inf_well_defined hux hvx huy hvy hu hv
  have step {z₁ z₂} {a₁ b₁ a₂ b₂ : Word} (ha1 : a₁.1 ⊆ sideSet z₁) (ha2 : a₂.1 ⊆ sideSet z₂)
      (heq : (⟦a₁⟧ : V140) = ⟦a₂⟧)
      (hi : (⟦⟨a₁.1 ∩ b₁.1, z₁, Finset.inter_subset_left.trans ha1⟩⟧ : V140) =
        ⟦⟨a₂.1 ∩ b₂.1, z₂, Finset.inter_subset_left.trans ha2⟩⟧) (hs : a₁.1 ⊆ b₁.1) :
      a₂.1 ⊆ b₂.1 := Finset.inter_eq_left.mp <| congrArg Subtype.val <| sideWord_inj
    (Finset.inter_subset_left.trans ha2) ha2 (hi.symm.trans ((congrArg Quotient.mk'
      (Subtype.ext (Finset.inter_eq_left.mpr hs))).trans heq))
  exact ⟨step hux huy hu hinf, step huy hux hu.symm hinf.symm⟩

/-! ### Quotient operations and partial order on $\mathcal{V}_{140}$ -/

/-- Bottom vertex $[[\emptyset]] \in \mathcal{V}_{140}$. -/
def v140Bot : V140 := ⟦emptyWord⟧
/-- Top vertex $[[x]] \in \mathcal{V}_{140}$. -/
def v140Top : V140 := ⟦fullWord .L1⟧
theorem v140Top_eq (x : Side) : (⟦fullWord x⟧ : V140) = v140Top :=
  Quotient.sound ⟨x, .L1, Finset.Subset.rfl, Finset.Subset.rfl, by simp⟩
theorem v140Bot_eq (x : Side) : (⟦⟨∅, x, Finset.empty_subset _⟩⟧ : V140) = v140Bot :=
  Quotient.sound ⟨.L1, .L1, Finset.empty_subset _, Finset.empty_subset _, rfl⟩

/-- Global orthocomplement operation $u^\perp$ on $\mathcal{V}_{140}$. -/
noncomputable def v140Compl : V140 → V140 :=
  Quotient.lift (fun w : Word ↦ ⟦⟨sideCompl w.2.choose w.1, w.2.choose, Finset.sdiff_subset⟩⟧)
    fun a b h ↦ v140Compl_well_defined a.2.choose_spec b.2.choose_spec (Quotient.sound h)
theorem v140Compl_mk {x : Side} {w : Word} (hw : w.1 ⊆ sideSet x) :
    v140Compl ⟦w⟧ = ⟦⟨sideCompl x w.1, x, Finset.sdiff_subset⟩⟧ := by
  rw [v140Compl, Quotient.lift_mk]; exact v140Compl_well_defined w.2.choose_spec hw rfl

/-- Partial meet operation $u \sqcap v$ on $\mathcal{V}_{140}$ (defined on compatible pairs). -/
noncomputable def v140Inf (u v : V140) : V140 :=
  let _ := Classical.propDecidable (v140Compat u v)
  if h : v140Compat u v then ⟦⟨h.choose_spec.choose.1 ∩ h.choose_spec.choose_spec.choose.1,
    h.choose, Finset.inter_subset_left.trans h.choose_spec.choose_spec.choose_spec.1⟩⟧
  else v140Bot

/-- Partial join operation $u \sqcup v$ on $\mathcal{V}_{140}$ (defined on compatible pairs). -/
noncomputable def v140Sup (u v : V140) : V140 :=
  let _ := Classical.propDecidable (v140Compat u v)
  if h : v140Compat u v then ⟦⟨h.choose_spec.choose.1 ∪ h.choose_spec.choose_spec.choose.1,
    h.choose, Finset.union_subset h.choose_spec.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.choose_spec.2.1⟩⟧ else v140Bot

theorem v140Inf_eq_mk {x : Side} {u v : Word} (hu : u.1 ⊆ sideSet x) (hv : v.1 ⊆ sideSet x) :
    v140Inf ⟦u⟧ ⟦v⟧ = ⟦⟨u.1 ∩ v.1, x, Finset.inter_subset_left.trans hu⟩⟧ := by
  have hc : v140Compat ⟦u⟧ ⟦v⟧ := ⟨x, u, v, hu, hv, rfl, rfl⟩
  dsimp only [v140Inf]; rw [dite_eq_left hc]; have hs := hc.choose_spec.choose_spec.choose_spec
  exact v140Inf_well_defined hs.1 hs.2.1 hu hv hs.2.2.1 hs.2.2.2
theorem v140Sup_eq_mk {x : Side} {u v : Word} (hu : u.1 ⊆ sideSet x) (hv : v.1 ⊆ sideSet x) :
    v140Sup ⟦u⟧ ⟦v⟧ = ⟦⟨u.1 ∪ v.1, x, Finset.union_subset hu hv⟩⟧ := by
  have hc : v140Compat ⟦u⟧ ⟦v⟧ := ⟨x, u, v, hu, hv, rfl, rfl⟩
  dsimp only [v140Sup]; rw [dite_eq_left hc]; have hs := hc.choose_spec.choose_spec.choose_spec
  exact v140Sup_well_defined hs.1 hs.2.1 hu hv hs.2.2.1 hs.2.2.2

theorem v140Bot_le (u : V140) : v140Le v140Bot u := Quotient.inductionOn u fun w ↦
  ⟨w.2.choose, ⟨∅, w.2.choose, Finset.empty_subset _⟩, w, Finset.empty_subset _,
    w.2.choose_spec, v140Bot_eq w.2.choose, rfl, Finset.empty_subset _⟩
theorem le_v140Top (u : V140) : v140Le u v140Top := Quotient.inductionOn u fun w ↦
  ⟨w.2.choose, w, fullWord w.2.choose, w.2.choose_spec, Finset.Subset.rfl, rfl,
    v140Top_eq w.2.choose, w.2.choose_spec⟩
theorem v140Le_refl (u : V140) : v140Le u u := Quotient.inductionOn u fun w ↦
  ⟨w.2.choose, w, w, w.2.choose_spec, w.2.choose_spec, rfl, rfl, Finset.Subset.rfl⟩
theorem v140Le_antisymm {u v : V140} (h1 : v140Le u v) (h2 : v140Le v u) : u = v := by
  rcases h1 with ⟨x, wu₁, wv₁, hux, hvx, rfl, rfl, h1s⟩
  rcases h2 with ⟨y, wv₂, wu₂, hvy, huy, hveq, hueq, h2s⟩
  rw [← Subtype.ext (Finset.Subset.antisymm h1s
    ((v140Le_well_defined hvx hux hvy huy hveq.symm hueq.symm).mpr h2s))]

private theorem check_pairs18_trans :
    let ps := pairs18Masks ++ pairs18Masks.map Prod.swap
    (ps.all fun q ↦ allLettersList.all fun a ↦ !(q.1.testBit (letterToFin a).1) ||
      allSidesList.all fun y ↦ (q.2 &&& sideMask y != q.2) || allLettersList.all fun c ↦
        !((sideMask y ^^^ q.2).testBit (letterToFin c).1) || allSidesList.any fun z ↦
          (sideMask z).testBit (letterToFin a).1 && (sideMask z).testBit (letterToFin c).1 &&
          decide (a ≠ c)) = true := by decide
private theorem pairs18_trans_step {q : ℕ × ℕ}
    (hq : q ∈ pairs18Masks ++ pairs18Masks.map Prod.swap) {a c : Letter} {y : Side}
    (ha : q.1.testBit (letterToFin a).1 = true) (hy : (q.2 &&& sideMask y) = q.2)
    (hc : (sideMask y ^^^ q.2).testBit (letterToFin c).1 = true) :
    ∃ z : Side, a ∈ sideSet z ∧ c ∈ sideSet z ∧ a ≠ c := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp check_pairs18_trans q hq) a
    (mem_allLettersList a)
  simp only [ha, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
  have h3 := List.all_eq_true.mp (((Bool.or_eq_true _ _).mp
    (h1 y (mem_allSidesList y))).resolve_left (by simp [hy])) c (mem_allLettersList c)
  rw [hc, Bool.not_true, Bool.false_or] at h3
  simp only [List.any_eq_true, Bool.and_eq_true, ← letterMask_sideSet, letterMask_testBit,
    decide_eq_true_eq] at h3
  rcases h3 with ⟨z, _, ⟨haz, hcz⟩, hac⟩; exact ⟨z, haz, hcz, hac⟩

theorem v140Le_trans {u v w : V140} (h1 : v140Le u v) (h2 : v140Le v w) : v140Le u w := by
  rcases h1 with ⟨x, wu, wv, hux, hvx, rfl, rfl, huv⟩
  rcases h2 with ⟨y, wv', ww, hvy, hwy, hveq, rfl, hvw⟩
  have hc1 := Finset.card_le_card huv; have hc2 := Finset.card_le_card hvw
  have hceq := cong_card_eq (v140_mk_eq_iff.mp hveq)
  have hwy4 : ww.1.card ≤ 4 := (Finset.card_le_card hwy).trans_eq (side_card y)
  by_cases hu0 : wu.1.card = 0
  · rw [show wu = ⟨∅, x, Finset.empty_subset _⟩ from Subtype.ext (Finset.card_eq_zero.mp hu0),
      v140Bot_eq x]; exact v140Bot_le _
  by_cases hw4 : ww.1.card = 4
  · rw [show ww = fullWord y from Subtype.ext (Finset.eq_of_subset_of_card_le hwy
      (by rw [hw4, fullWord_val, side_card y])), v140Top_eq y]; exact le_v140Top _
  by_cases huv_eq : wu.1.card = wv.1.card
  · rw [show wu = wv from Subtype.ext (Finset.eq_of_subset_of_card_le huv huv_eq.ge), ← hveq]
    exact ⟨y, wv', ww, hvy, hwy, rfl, rfl, hvw⟩
  by_cases hvw_eq : wv'.1.card = ww.1.card
  · have h := Subtype.ext (Finset.eq_of_subset_of_card_le hvw hvw_eq.ge); subst h
    exact ⟨x, wu, wv, hux, hvx, rfl, hveq.symm, huv⟩
  have ⟨hu1, hv2, hv2', hw3⟩ :
      wu.1.card = 1 ∧ wv.1.card = 2 ∧ wv'.1.card = 2 ∧ ww.1.card = 3 := by omega
  rcases (cong_two_letter_iff wv wv' hv2 hv2').mp (v140_mk_eq_iff.mp hveq.symm) with heq | hp
  · exact ⟨y, wu, ww, (heq ▸ hvy).trans' huv, hwy, rfl, rfl, huv.trans (heq ▸ hvw)⟩
  have hpair : (letterMask wv.1, letterMask wv'.1) ∈
      pairs18Masks ++ pairs18Masks.map Prod.swap := by
    rcases hp with h | h <;> simp [(mem_pairs18_iff_mask _ _).mp h]
  rcases Finset.card_eq_one.mp hu1 with ⟨a, hua⟩
  rcases Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hwy, side_card y, hw3] :
    (sideSet y \ ww.1).card = 1) with ⟨c, hcy⟩
  have hww : ww.1 = sideSet y \ {c} := by rw [← hcy, Finset.sdiff_sdiff_eq_self hwy]
  have hc_in : c ∈ sideSet y := (Finset.mem_sdiff.mp (hcy ▸ Finset.mem_singleton_self c)).1
  rcases pairs18_trans_step hpair
    (by simpa [letterMask_testBit] using huv (hua ▸ Finset.mem_singleton_self a))
    (by rwa [← letterMask_sideSet y, ← letterMask_subset_iff])
    (by simp only [← letterMask_sideSet y, ← letterMask_sdiff hvy, letterMask_testBit,
          decide_eq_true_eq, Finset.mem_sdiff]
        exact ⟨hc_in, fun hcw ↦ (Finset.mem_sdiff.mp (hww ▸ hvw hcw)).2
          (Finset.mem_singleton_self c)⟩) with ⟨z, haz, hcz, hac⟩
  let ww' : Word := ⟨sideSet z \ {c}, z, Finset.sdiff_subset⟩
  have hsub : wu.1 ⊆ ww'.1 := hua ▸ Finset.singleton_subset_iff.mpr
    (Finset.mem_sdiff.mpr ⟨haz, Finset.notMem_singleton.mpr hac⟩)
  exact ⟨z, wu, ww', hsub.trans Finset.sdiff_subset, Finset.sdiff_subset, rfl,
    v140_mk_eq_iff.mpr ((cong_three_letter_iff ww' ww (by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hcz), side_card z,
        Finset.card_singleton]) hw3).mpr ⟨c, z, y, hcz, hc_in, rfl, hww⟩), hsub⟩

instance instLEv140 : LE V140 := ⟨v140Le⟩
noncomputable instance instComplV140 : Compl V140 := ⟨v140Compl⟩
instance instBotV140 : Bot V140 := ⟨v140Bot⟩
instance instTopV140 : Top V140 := ⟨v140Top⟩
instance instPartialOrderV140 : PartialOrder V140 where
  le := v140Le; le_refl := v140Le_refl
  le_trans _ _ _ := v140Le_trans; le_antisymm _ _ := v140Le_antisymm
instance instBoundedOrderV140 : BoundedOrder V140 where
  le_top := le_v140Top; bot_le := v140Bot_le
theorem v140Bot_ne_v140Top : v140Bot ≠ v140Top := fun h ↦ by
  have hs := congrArg v140Size h; simp [v140Bot, v140Top, side_card] at hs
instance instNontrivialV140 : Nontrivial V140 := ⟨⟨v140Bot, v140Top, v140Bot_ne_v140Top⟩⟩
theorem v140Le_iff (u v : V140) : u ≤ v ↔ v140Le u v := Iff.rfl
theorem v140Compl_eq (u : V140) : uᶜ = v140Compl u := rfl
theorem v140Bot_eq_bot : (⊥ : V140) = v140Bot := rfl
theorem v140Top_eq_top : (⊤ : V140) = v140Top := rfl

/-! ### Boolean algebra transport onto side blocks -/

/-- Scoped Boolean algebra structure on subsets of a fixed side `x`. -/
scoped instance instBooleanAlgebraSideSubset (x : Side) :
    BooleanAlgebra {w : Finset Letter // w ⊆ sideSet x} :=
  let S := {w : Finset Letter // w ⊆ sideSet x}
  let _ : Max S := ⟨fun a b ↦ ⟨a.1 ∪ b.1, Finset.union_subset a.2 b.2⟩⟩
  let _ : Min S := ⟨fun a b ↦ ⟨a.1 ∩ b.1, Finset.inter_subset_left.trans a.2⟩⟩
  let _ : Top S := ⟨⟨sideSet x, Finset.Subset.rfl⟩⟩
  let _ : Bot S := ⟨⟨∅, Finset.empty_subset _⟩⟩
  let _ : Compl S := ⟨fun a ↦ ⟨sideSet x \ a.1, Finset.sdiff_subset⟩⟩
  let _ : SDiff S := ⟨fun a b ↦ ⟨a.1 \ b.1, Finset.sdiff_subset.trans a.2⟩⟩
  let _ : HImp S :=
    ⟨fun a b ↦ ⟨b.1 ∪ (sideSet x \ a.1), Finset.union_subset b.2 Finset.sdiff_subset⟩⟩
  let _ : DistribLattice S :=
    Subtype.coe_injective.distribLattice Subtype.val .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  @BooleanAlgebra.mk S _ _ _ _ _ _ (fun _ _ hz ↦ ((Finset.mem_sdiff.mp
    (Finset.mem_inter.mp hz).2).2 (Finset.mem_inter.mp hz).1).elim)
    (fun a z (hz : z ∈ sideSet x) ↦ Finset.mem_union.mpr (by
      by_cases h : z ∈ a.1 <;> [exact Or.inl h; exact Or.inr (Finset.mem_sdiff.mpr ⟨hz, h⟩)]))
    (fun a ↦ a.2) (fun _ ↦ Finset.empty_subset _) (fun a b ↦ Subtype.ext <| Finset.ext fun z ↦ by
      have := @a.2 z; change z ∈ a.1 \ b.1 ↔ z ∈ a.1 ∩ (sideSet x \ b.1)
      simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto) (fun _ _ ↦ Subtype.ext rfl)

/-- Canonical bijection between subsets of side $x$ and the side block $\mathcal{B}_x$. -/
@[expose] noncomputable def sideMap (x : Side) :
    {w : Finset Letter // w ⊆ sideSet x} ≃ sideBlock x where
  toFun w := ⟨⟦⟨w.1, x, w.2⟩⟧, ⟨⟨w.1, x, w.2⟩, w.2, rfl⟩⟩
  invFun v := ⟨v.2.choose.1, v.2.choose_spec.1⟩
  left_inv w := let p : sideBlock x := ⟨⟦⟨w.1, x, w.2⟩⟧, ⟨⟨w.1, x, w.2⟩, w.2, rfl⟩⟩
    Subtype.ext (congrArg (·.1) (sideWord_inj p.2.choose_spec.1 w.2 p.2.choose_spec.2))
  right_inv v := Subtype.ext v.2.choose_spec.2

@[simp] theorem sideMap_apply (x : Side) (w : {w : Finset Letter // w ⊆ sideSet x}) :
    (sideMap x w : V140) = ⟦⟨w.1, x, w.2⟩⟧ := rfl
theorem sideMap_le_iff (x : Side) (u v : {w : Finset Letter // w ⊆ sideSet x}) :
    (sideMap x u : V140) ≤ (sideMap x v : V140) ↔ u ≤ v :=
  ⟨fun ⟨_, _, _, hux, hvx, hu, hv, hsub⟩ ↦ (v140Le_well_defined hux hvx u.2 v.2 hu hv).mp hsub,
   fun h ↦ ⟨x, ⟨u.1, x, u.2⟩, ⟨v.1, x, v.2⟩, u.2, v.2, rfl, rfl, h⟩⟩

/-- Order isomorphism between subsets of side $x$ and the side block $\mathcal{B}_x$. -/
@[expose] noncomputable def sideOrderIso (x : Side) :
    {w : Finset Letter // w ⊆ sideSet x} ≃o sideBlock x where
  toEquiv := sideMap x; map_rel_iff' := sideMap_le_iff x _ _

@[simp] theorem sideOrderIso_apply (x : Side) (w : {w : Finset Letter // w ⊆ sideSet x}) :
    (sideOrderIso x w : V140) = ⟦⟨w.1, x, w.2⟩⟧ := rfl
theorem v140Bot_mem_sideBlock (x : Side) : v140Bot ∈ sideBlock x :=
  ⟨⟨∅, x, Finset.empty_subset _⟩, Finset.empty_subset _, v140Bot_eq x⟩
theorem v140Top_mem_sideBlock (x : Side) : v140Top ∈ sideBlock x :=
  ⟨fullWord x, Finset.Subset.rfl, v140Top_eq x⟩
theorem v140Compl_mem_sideBlock {x : Side} {u : V140} (hu : u ∈ sideBlock x) : uᶜ ∈ sideBlock x :=
  let ⟨w, hw, h⟩ := hu
  ⟨⟨sideCompl x w.1, x, Finset.sdiff_subset⟩, Finset.sdiff_subset, h ▸ (v140Compl_mk hw).symm⟩
theorem v140Inf_mem_sideBlock {x : Side} {u v : V140} (hu : u ∈ sideBlock x)
    (hv : v ∈ sideBlock x) : v140Inf u v ∈ sideBlock x := let ⟨wu, hux, hu'⟩ := hu
  let ⟨wv, hvx, hv'⟩ := hv; ⟨⟨wu.1 ∩ wv.1, x, Finset.inter_subset_left.trans hux⟩,
    Finset.inter_subset_left.trans hux, hu' ▸ hv' ▸ (v140Inf_eq_mk hux hvx).symm⟩
theorem v140Sup_mem_sideBlock {x : Side} {u v : V140} (hu : u ∈ sideBlock x)
    (hv : v ∈ sideBlock x) : v140Sup u v ∈ sideBlock x := let ⟨wu, hux, hu'⟩ := hu
  let ⟨wv, hvx, hv'⟩ := hv; ⟨⟨wu.1 ∪ wv.1, x, Finset.union_subset hux hvx⟩,
    Finset.union_subset hux hvx, hu' ▸ hv' ▸ (v140Sup_eq_mk hux hvx).symm⟩

/-- Induced `BooleanAlgebra` structure on the side block $\mathcal{B}_x$. -/
@[expose, instance_reducible] noncomputable def sideBlockBooleanAlgebra (x : Side) :
    BooleanAlgebra (sideBlock x) :=
  let e := (sideOrderIso x).symm
  let _ : Max (sideBlock x) := ⟨fun u v ↦ ⟨v140Sup u.1 v.1, v140Sup_mem_sideBlock u.2 v.2⟩⟩
  let _ : Min (sideBlock x) := ⟨fun u v ↦ ⟨v140Inf u.1 v.1, v140Inf_mem_sideBlock u.2 v.2⟩⟩
  let _ : Top (sideBlock x) := ⟨⟨v140Top, v140Top_mem_sideBlock x⟩⟩
  let _ : Bot (sideBlock x) := ⟨⟨v140Bot, v140Bot_mem_sideBlock x⟩⟩
  let _ : Compl (sideBlock x) := ⟨fun u ↦ ⟨(u.1)ᶜ, v140Compl_mem_sideBlock u.2⟩⟩
  let _ : SDiff (sideBlock x) :=
    ⟨fun u v ↦ ⟨v140Inf u.1 (v.1)ᶜ, v140Inf_mem_sideBlock u.2 (v140Compl_mem_sideBlock v.2)⟩⟩
  let _ : HImp (sideBlock x) :=
    ⟨fun u v ↦ ⟨v140Sup v.1 (u.1)ᶜ, v140Sup_mem_sideBlock v.2 (v140Compl_mem_sideBlock u.2)⟩⟩
  let wu (u : sideBlock x) : Word := ⟨(e u).1, x, (e u).2⟩
  have heu (u : sideBlock x) : (⟦wu u⟧ : V140) = u.1 :=
    congrArg Subtype.val ((sideOrderIso x).apply_symm_apply u)
  have hmap {a : sideBlock x} {b : {w : Finset Letter // w ⊆ sideSet x}}
      (h : (⟦⟨b.1, x, b.2⟩⟧ : V140) = a.1) : e a = b :=
    (sideOrderIso x).symm_apply_eq.mpr (Subtype.ext h.symm)
  e.injective.booleanAlgebra e (fun {u v} ↦ e.map_rel_iff) (fun {u v} ↦ e.lt_iff_lt)
    (fun u v ↦ hmap (by change _ = v140Sup u.1 v.1; rw [← heu u, ← heu v,
      v140Sup_eq_mk (u := wu u) (v := wu v) (e u).2 (e v).2]; rfl))
    (fun u v ↦ hmap (by change _ = v140Inf u.1 v.1; rw [← heu u, ← heu v,
      v140Inf_eq_mk (u := wu u) (v := wu v) (e u).2 (e v).2]; rfl))
    (hmap (v140Top_eq x)) (hmap (v140Bot_eq x))
    (fun u ↦ hmap (by change _ = (u.1)ᶜ; rw [← heu u, v140Compl_eq,
      v140Compl_mk (w := wu u) (e u).2]; rfl))
    (fun u v ↦ hmap (by
      change _ = v140Inf u.1 (v.1)ᶜ
      rw [← heu u, ← heu v, v140Compl_eq, v140Compl_mk (w := wu v) (e v).2,
        v140Inf_eq_mk (u := wu u) (e u).2 Finset.sdiff_subset]
      exact congrArg (Quotient.mk _) (Subtype.ext <| (congrArg (· \ (e v).1)
        (Finset.inter_eq_left.mpr (e u).2).symm).trans (Finset.inter_sdiff_assoc _ _ _))))
    (fun u v ↦ hmap (by change _ = v140Sup v.1 (u.1)ᶜ; rw [← heu u, ← heu v,
      v140Compl_eq, v140Compl_mk (w := wu u) (e u).2,
      v140Sup_eq_mk (u := wu v) (e v).2 Finset.sdiff_subset]; rfl))

private theorem mem_sideBlock_iff_key (x : Side) (v : V140) :
    v ∈ sideBlock x ↔ v140KeyNat v ∈ sideKeysNat x := by rw [mem_sideKeysNat_iff]; exact
  ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h ▸ rfl⟩, fun ⟨w, hw, hk⟩ ↦ ⟨w, hw, v140KeyNat_injective hk⟩⟩

/-- Decidable membership in a side block $\mathcal{B}_x$. -/
def decMemSideBlock (x : Side) (v : V140) : Decidable (v ∈ sideBlock x) :=
  decidable_of_iff (v140KeyNat v ∈ sideKeysNat x) (mem_sideBlock_iff_key x v).symm
instance instDecidableMemSideBlock (x : Side) : DecidablePred (· ∈ sideBlock x) :=
  decMemSideBlock x

/-- Every side block $\mathcal{B}_x$ has cardinality $16$. -/
theorem sideBlock_card (x : Side) : Fintype.card (sideBlock x) = 16 := by
  let e : {w : Finset Letter // w ⊆ sideSet x} ≃ (sideSet x).powerset :=
    ⟨fun w ↦ ⟨w.1, Finset.mem_powerset.mpr w.2⟩,
     fun w ↦ ⟨w.1, Finset.mem_powerset.mp w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr ((sideMap x).symm.trans e), Fintype.card_coe,
    Finset.card_powerset, side_card x]; rfl

theorem sideBlock_coe_bot (x : Side) : ((@Bot.bot (sideBlock x)
    (sideBlockBooleanAlgebra x).toBot : sideBlock x) : V140) = v140Bot := rfl
theorem sideBlock_coe_top (x : Side) : ((@Top.top (sideBlock x)
    (sideBlockBooleanAlgebra x).toTop : sideBlock x) : V140) = v140Top := rfl
theorem sideBlock_coe_compl (x : Side) (u : sideBlock x) : ((@Compl.compl (sideBlock x)
    (sideBlockBooleanAlgebra x).toCompl u : sideBlock x) : V140) = (u.1)ᶜ := rfl
theorem sideBlock_coe_inf (x : Side) (u v : sideBlock x) : ((@Min.min (sideBlock x)
    (sideBlockBooleanAlgebra x).toMin u v : sideBlock x) : V140) = v140Inf u.1 v.1 := rfl
theorem sideBlock_coe_sup (x : Side) (u v : sideBlock x) : ((@Max.max (sideBlock x)
    (sideBlockBooleanAlgebra x).toMax u v : sideBlock x) : V140) = v140Sup u.1 v.1 := rfl

/-! ### Block intersections and pairwise compatibility (Incidence Lemma (6)-(7)) -/

private theorem check_inter_card : (allSidesList.all fun x ↦ allSidesList.all fun y ↦
    (x == y) || decide (((sideKeysNat x).filter (· ∈ sideKeysNat y)).length ∈ [2, 4, 8])) =
  true := by decide

/-- For distinct sides $x \ne y$, $|\mathcal{B}_x \cap \mathcal{B}_y| \in \{2, 4, 8\}$. -/
theorem inter_block_card_mem {x y : Side} (h : x ≠ y) :
    (Finset.univ.filter fun v : V140 ↦ v ∈ sideBlock x ∧ v ∈ sideBlock y).card ∈
      ({2, 4, 8} : Finset ℕ) := by
  have hcard := filter_card_eq_list
    (of_decide_eq_true (List.all_eq_true.mp check_sideKeysNat_nodup x (mem_allSidesList x)))
    v140KeyNat v140KeyNat_injective (fun k hk ↦ ⟦(mem_sideKeysNat_iff.mp hk).choose⟧)
    (fun k hk ↦ (mem_sideKeysNat_iff.mp hk).choose_spec.2)
    (p := fun v : V140 ↦ v ∈ sideBlock x ∧ v ∈ sideBlock y) (· ∈ sideKeysNat y)
    fun v ↦ by simp only [mem_sideBlock_iff_key, decide_eq_true_eq]
  have hc := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp (List.all_eq_true.mp check_inter_card
    x (mem_allSidesList x)) y (mem_allSidesList y))
  rw [hcard]; simpa using of_decide_eq_true (hc.resolve_left (by simp [h]))

/-- For any two sides $x, y$, $\mathcal{B}_x \cap \mathcal{B}_y$ is closed under complement,
meet, and join. -/
theorem inter_block_closed {x y : Side} {u v : V140}
    (hux : u ∈ sideBlock x) (huy : u ∈ sideBlock y)
    (hvx : v ∈ sideBlock x) (hvy : v ∈ sideBlock y) :
    uᶜ ∈ sideBlock x ∧ uᶜ ∈ sideBlock y ∧ v140Inf u v ∈ sideBlock x ∧
    v140Inf u v ∈ sideBlock y ∧ v140Sup u v ∈ sideBlock x ∧ v140Sup u v ∈ sideBlock y :=
  ⟨v140Compl_mem_sideBlock hux, v140Compl_mem_sideBlock huy, v140Inf_mem_sideBlock hux hvx,
   v140Inf_mem_sideBlock huy hvy, v140Sup_mem_sideBlock hux hvx, v140Sup_mem_sideBlock huy hvy⟩

private def sideKeysTable : List (Side × List ℕ) := allSidesList.map fun x ↦ (x, sideKeysNat x)
private def keySidesMask (k : ℕ) : ℕ :=
  foldBits (fun p : Side × List ℕ ↦ (sideToFin p.1).1) (fun p ↦ decide (k ∈ p.2)) sideKeysTable
private def groups33Lit : List ℕ :=
  [201, 785, 1409, 1601, 2369, 2689, 3105, 12298, 49170, 90114, 102402, 151554, 172034,
   196642, 266376, 270408, 528456, 532616, 786444, 1065488, 1081616, 2113808, 2130448,
   3145748, 4261920, 4326432, 5767172, 6553604, 8455200, 8521760, 9699332, 11010052, 12582948]
private def compat33 (g : ℕ) : List ℕ := groups33Lit.filter fun t ↦ (g &&& t) != 0
private theorem keySidesMask_lt (k : ℕ) : keySidesMask k < 2 ^ 24 :=
  foldBits_lt (α := Side × List ℕ) (fun p ↦ (sideToFin p.1).1) (fun p ↦ (sideToFin p.1).2) _ _
private theorem v140_mem_sideBlock_iff_bit (v : V140) (x : Side) :
    v ∈ sideBlock x ↔ (keySidesMask (v140KeyNat v)).testBit (sideToFin x).1 = true := by
  rw [mem_sideBlock_iff_key, keySidesMask, foldBits_testBit, List.any_eq_true]
  simp only [sideKeysTable, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun hk ↦ ⟨_, ⟨x, mem_allSidesList x, rfl⟩, hk, rfl⟩,
    fun ⟨_, ⟨y, _, rfl⟩, hkp, hyx⟩ ↦ by rwa [← Side.finEquiv.injective (Fin.ext hyx)]⟩
private theorem check_key_kinds :
    ((List.range 17).all fun r ↦ (keyBucket r).all fun k ↦ let g := keySidesMask k
      (g == 16777215) || (maskCard g == 1) || ((maskCard g == 4) && decide (g ∈ groups33Lit))) =
    true := by decide
private theorem check_groups33_h1 : (groups33Lit.all fun g1 ↦ groups33Lit.all fun g2 ↦
    (g1 == g2) || decide (maskCard (g1 &&& g2) ≤ 2)) = true := by decide
private theorem check_groups33_h2 : (groups33Lit.all fun g1 ↦ (compat33 g1).all fun g2 ↦
    (compat33 g1).all fun g3 ↦ (g2 &&& g3 == 0) || (g1 &&& g2 &&& g3 != 0)) = true := by decide
private theorem check_groups33_h3 : (groups33Lit.all fun g1 ↦ (compat33 g1).all fun g2 ↦
  (maskCard (g1 &&& g2) != 2) || (List.range 24).all fun i ↦ !((g1 &&& g2).testBit i) ||
    (List.range 24).all fun j ↦ (i == j) || !((g1 &&& g2).testBit j) ||
      ((compat33 g1).filter fun t ↦ (g2 &&& t) != 0).all fun g3 ↦
        ((compat33 g1).filter fun t ↦ (g2 &&& t) != 0).all fun g4 ↦
          g3.testBit i || g4.testBit j || (g3 &&& g4 == 0)) = true := by decide
private theorem mask16777215_bits :
    (allSidesList.all fun x ↦ (16777215 : ℕ).testBit (sideToFin x).1) = true := by decide

/-- Any finite set of pairwise compatible vertices lies in some side block $\mathcal{B}_x$. -/
theorem exists_side_of_pairwise_compat_finset (s : Finset V140)
    (hs : ∀ u ∈ s, ∀ v ∈ s, v140Compat u v) : ∃ x : Side, ∀ u ∈ s, u ∈ sideBlock x := by
  let gm (u : V140) := keySidesMask (v140KeyNat u); let s' := s.filter fun u ↦ gm u ≠ 16777215
  have hri (i : ℕ) (hi : i < 24) : (sideToFin (finToSide ⟨i, hi⟩)).1 = i :=
    congrArg Fin.val (Side.finEquiv.right_inv ⟨i, hi⟩)
  have huniv {u : V140} (hu : gm u = 16777215) (x : Side) : u ∈ sideBlock x :=
    (v140_mem_sideBlock_iff_bit u x).mpr (show (gm u).testBit (sideToFin x).1 = true from
      hu ▸ List.all_eq_true.mp mask16777215_bits x (mem_allSidesList x))
  have hcand {u} (hu : u ∈ s) {v} (hv : v ∈ s) : gm u &&& gm v ≠ 0 := fun hz ↦ by
    rcases (v140Compat_iff u v).mp (hs u hu v hv) with ⟨x, hux, hvx⟩
    have hb := congrArg (·.testBit (sideToFin x).1) hz
    rw [Nat.testBit_and, (v140_mem_sideBlock_iff_bit u x).mp hux,
      (v140_mem_sideBlock_iff_bit v x).mp hvx, Nat.zero_testBit] at hb; cases hb
  by_cases hs' : s' = ∅
  · exact ⟨.L1, fun u hu ↦ huniv (by_contra fun h ↦
      Finset.notMem_empty u (hs' ▸ Finset.mem_filter.mpr ⟨hu, h⟩)) _⟩
  have hkind {u} (hu : u ∈ s') :
      maskCard (gm u) = 1 ∨ (maskCard (gm u) = 4 ∧ gm u ∈ groups33Lit) := by
    rcases List.mem_flatMap.mp ((mem_validKeyNats_iff _).mpr ⟨u, rfl⟩) with ⟨r, hr, hkr⟩
    simpa [gm, (Finset.mem_filter.mp hu).2] using
      List.all_eq_true.mp (List.all_eq_true.mp check_key_kinds r hr) _ hkr
  by_cases h1 : ∃ u ∈ s', maskCard (gm u) = 1
  · rcases h1 with ⟨u, hu, hc1⟩
    rcases exists_bit_of_ne_zero (keySidesMask_lt (v140KeyNat u)) (fun hz ↦ by
      simp [gm, hz, maskCard, pop4] at hc1) with ⟨i, hi, hbi⟩
    refine ⟨finToSide ⟨i, hi⟩, fun v hv ↦ ?_⟩
    rcases (v140Compat_iff u v).mp (hs u (Finset.mem_filter.mp hu).1 v hv) with ⟨y, huy, hvy⟩
    exact (Side.finEquiv.injective (Fin.ext (unique_bit_of_maskCard_eq_one (keySidesMask_lt _)
      hc1 ((v140_mem_sideBlock_iff_bit u y).mp huy) (hri i hi ▸ hbi)))) ▸ hvy
  push Not at h1; let F : Finset ℕ := s'.image gm
  have hFsub {g} (hg : g ∈ F) : g ∈ groups33Lit ∧ maskCard g = 4 ∧ g < 2 ^ 24 :=
    let ⟨_, hu, e⟩ := Finset.mem_image.mp hg
    e ▸ (hkind hu).elim (absurd · (h1 _ hu)) fun ⟨h4, hl⟩ ↦ ⟨hl, h4, keySidesMask_lt _⟩
  have hFinter {g1 g2} (hg1 : g1 ∈ F) (hg2 : g2 ∈ F) : g1 &&& g2 ≠ 0 :=
    let ⟨_, hu1, e1⟩ := Finset.mem_image.mp hg1; let ⟨_, hu2, e2⟩ := Finset.mem_image.mp hg2
    e1 ▸ e2 ▸ hcand (Finset.mem_filter.mp hu1).1 (Finset.mem_filter.mp hu2).1
  have hcomp {g1 g2} (hg1 : g1 ∈ F) (hg2 : g2 ∈ F) : g2 ∈ compat33 g1 :=
    List.mem_filter.mpr ⟨(hFsub hg2).1, bne_iff_ne.mpr (hFinter hg1 hg2)⟩
  have h_common_bit : ∃ i < 24, ∀ g ∈ F, g.testBit i = true := by
    by_cases hcard1 : ∃ g1 ∈ F, ∃ g2 ∈ F, g1 ≠ g2 ∧ maskCard (g1 &&& g2) = 1
    · rcases hcard1 with ⟨g1, hg1, g2, hg2, _, hc1⟩
      have hg2lt := Nat.and_lt_two_pow g1 (hFsub hg2).2.2
      rcases exists_bit_of_ne_zero hg2lt (hFinter hg1 hg2) with ⟨i, hi, hbi⟩
      refine ⟨i, hi, fun g3 hg3 ↦ ?_⟩
      have hH2 : g1 &&& g2 &&& g3 ≠ 0 := by
        simpa [hFinter hg2 hg3] using
          List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check_groups33_h2 g1
            (hFsub hg1).1) g2 (hcomp hg1 hg2)) g3 (hcomp hg1 hg3)
      rcases exists_bit_of_ne_zero (Nat.and_lt_two_pow (g1 &&& g2) (hFsub hg3).2.2) hH2 with
        ⟨j, _, hbj⟩
      simp only [Nat.testBit_and, Bool.and_eq_true] at hbj
      exact (unique_bit_of_maskCard_eq_one hg2lt hc1
        (by rw [Nat.testBit_and, hbj.1.1, hbj.1.2]; rfl) hbi) ▸ hbj.2
    by_cases hpair : ∃ g1 ∈ F, ∃ g2 ∈ F, g1 ≠ g2
    · rcases hpair with ⟨g1, hg1, g2, hg2, hne12⟩
      have hH1 : maskCard (g1 &&& g2) ≤ 2 := by simpa [hne12] using (List.all_eq_true.mp
        (List.all_eq_true.mp check_groups33_h1 g1 (hFsub hg1).1) g2 (hFsub hg2).1)
      have h2c : maskCard (g1 &&& g2) = 2 := by
        have := maskCard_pos_of_ne_zero (Nat.and_lt_two_pow g1 (hFsub hg2).2.2) (hFinter hg1 hg2)
        have : maskCard (g1 &&& g2) ≠ 1 := fun hc ↦ hcard1 ⟨g1, hg1, g2, hg2, hne12, hc⟩; omega
      rcases two_bits_of_maskCard_eq_two h2c with ⟨i, hi, j, hj, hij, hbi, hbj⟩
      by_cases halli : ∀ g ∈ F, g.testBit i = true; · exact ⟨i, hi, halli⟩
      push Not at halli; rcases halli with ⟨g3, hg3, hbi3⟩
      refine ⟨j, hj, fun g4 hg4 ↦ by_contra fun hbj4 ↦ ?_⟩
      have hn12 {g : ℕ} (hg : g ∈ F) : g ∈ (compat33 g1).filter fun t ↦ (g2 &&& t) != 0 :=
        List.mem_filter.mpr ⟨hcomp hg1 hg, bne_iff_ne.mpr (hFinter hg2 hg)⟩
      have h34 := List.all_eq_true.mp (List.all_eq_true.mp check_groups33_h3 g1 (hFsub hg1).1)
        g2 (hcomp hg1 hg2)
      simp only [h2c, bne_self_eq_false, Bool.false_or, List.all_eq_true, List.mem_range] at h34
      have h3i := h34 i hi
      simp only [hbi, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h3i
      have h3j := h3i j hj
      simp only [beq_false_of_ne hij, hbj, Bool.not_true, Bool.false_or, List.all_eq_true] at h3j
      have hfin := h3j g3 (hn12 hg3) g4 (hn12 hg4)
      simp only [Bool.eq_false_iff.mpr hbi3, Bool.eq_false_iff.mpr hbj4, Bool.false_or,
        beq_iff_eq] at hfin; exact hFinter hg3 hg4 hfin
    push Not at hpair; rcases ((Finset.nonempty_iff_ne_empty.mpr hs').image gm) with ⟨g1, hg1⟩
    rcases exists_bit_of_ne_zero (hFsub hg1).2.2 (fun hz ↦ by
      simpa [hz, maskCard, pop4] using (hFsub hg1).2.1) with ⟨i, hi, hbi⟩
    exact ⟨i, hi, fun g hg ↦ hpair g1 hg1 g hg ▸ hbi⟩
  rcases h_common_bit with ⟨i, hi, hbits⟩; refine ⟨finToSide ⟨i, hi⟩, fun u hu ↦ ?_⟩
  refine if hu' : gm u = 16777215 then huniv hu' _ else (v140_mem_sideBlock_iff_bit u _).mpr ?_
  rw [hri i hi]; exact hbits _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hu'⟩, rfl⟩)

/-- **Incidence Lemma (7)**: any set of pairwise compatible vertices in $\mathcal{V}_{140}$ is
contained in some side block $\mathcal{B}_x$. -/
theorem exists_side_of_pairwise_compat (S : Set V140)
    (hS : ∀ u ∈ S, ∀ v ∈ S, v140Compat u v) : ∃ x : Side, S ⊆ sideBlock x := by
  classical
  obtain ⟨x, hx⟩ := exists_side_of_pairwise_compat_finset (Finset.univ.filter (· ∈ S))
    fun u hu v hv ↦ hS u (Finset.mem_filter.mp hu).2 v (Finset.mem_filter.mp hv).2
  exact ⟨x, fun u hu ↦ hx u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩

end arxiv_2608_09262

end Papers
