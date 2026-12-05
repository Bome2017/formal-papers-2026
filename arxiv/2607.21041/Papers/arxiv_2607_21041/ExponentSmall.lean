module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Vaughan-Lee, "The exponents of
   $p$-groups of maximal class and their Schur multipliers", arXiv:2607.21041,
   https://arxiv.org/abs/2607.21041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21041.Prelims
public import Papers.arxiv_2607_21041.PrimeExpGroup
public import Papers.arxiv_2607_21041.PrimeSqExpGroup

import PaperLib.GroupTheory.Commutator.GradedLie
import PaperLib.GroupTheory.Commutator.HallPetrescu
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Small-Order Exponents of Maximal-Class $p$-Groups (`arXiv:2607.21041`, Section 3)

This module formalizes the $n = p + 1$ case of Section 3 of Michael Vaughan-Lee, *"The exponents
of $p$-groups of maximal class and their Schur multipliers"* (`arXiv:2607.21041`, `maxclassexp.tex`,
lines 99–148), showing that every maximal-class $p$-group of order $p^{p+1}$ ($p > 2$ prime) has
exact exponent $p^2$, and re-exports the $3 \le n \le p$ exponent-$p$ and exponent-$p^2$ witness
groups from `PrimeExpGroup` and `PrimeSqExpGroup`.

## Main declarations

* `Papers.arxiv_2607_21041.hallPetrescu_pow_prime_of_lowerCentralSeries_eq_bot`: universal
  Hall--Petrescu identity $(sx)^p \equiv s^p x^p \cdot ([x,_{p-1} s]^E [[x,_{p-2} s], x]^K)^{-1}$
  in groups satisfying $\gamma_p(H) = \bot$ and $[H, H]^p = 1$, with $p \mid 1 + E$.
* `Papers.arxiv_2607_21041.exponent_eq_prime_sq_of_natCard_eq_prime_pow_succ`: every
  maximal-class $p$-group of order $p^{p+1}$ ($p > 2$ prime) has exact exponent $p^2$.

## Source correspondence

* `maxclassexp.tex`, Section 3 (lines 99–148).

## Formalization Notes

* None in this module.
-/

public section

namespace Papers.arxiv_2607_21041

open Subgroup
open PaperLib.Subgroup
open scoped commutatorElement

private def iteratedLie {L : Type*} [LieRing L] : List L → L
  | [] => 0
  | [x] => x
  | x :: y :: xs => ⁅x, iteratedLie (y :: xs)⁆

private def adRightLie {L : Type*} [LieRing L] (s : L) : ℕ → L →ₗ[ℤ] L
  | 0 => LinearMap.id
  | j + 1 =>
    { toFun := fun x ↦ ⁅adRightLie s j x, s⁆, map_add' := fun x y ↦ by simp [add_lie],
      map_smul' := fun c x ↦ by simp }

private lemma iteratedLie_eq_zero_of_count_true_eq_zero {L : Type*} [LieRing L] (s x : L) :
    ∀ {l : List Bool}, 2 ≤ l.length → l.count true = 0 →
      iteratedLie (l.map fun b ↦ if b then x else s) = 0
  | [], hl, _ => by simp at hl
  | [_], hl, _ => by simp at hl
  | [b₁, b₂], _, hc => by cases b₁ <;> cases b₂ <;> simp [iteratedLie] at hc ⊢
  | b₁ :: b₂ :: b₃ :: bs, _, hc => by
    cases b₁
    · have ih := iteratedLie_eq_zero_of_count_true_eq_zero s x (l := b₂ :: b₃ :: bs)
        (by simp) (by simpa using hc)
      change ⁅s, iteratedLie ((b₂ :: b₃ :: bs).map fun b ↦ if b then x else s)⁆ = 0
      rw [ih, lie_zero]
    · simp at hc

private def sgnOne : List Bool → ℤ
  | [] => 0
  | [b] => if b then 1 else 0
  | [true, false] => 1
  | [false, true] => -1
  | [_, _] => 0
  | b₁ :: b₂ :: b₃ :: bs => if b₁ then 0 else -sgnOne (b₂ :: b₃ :: bs)

private lemma iteratedLie_of_count_true_eq_one {L : Type*} [LieRing L] (s x : L) :
    ∀ {l : List Bool}, l.count true = 1 →
      iteratedLie (l.map fun b ↦ if b then x else s) = sgnOne l • adRightLie s (l.length - 1) x
  | [], hc => by simp at hc
  | [b], hc => by cases b <;> simp [sgnOne, iteratedLie, adRightLie] at hc ⊢
  | [b₁, b₂], hc => by cases b₁ <;> cases b₂ <;> simp [sgnOne, iteratedLie, adRightLie] at hc ⊢
  | b₁ :: b₂ :: b₃ :: bs, hc => by
    let tail := b₂ :: b₃ :: bs
    cases b₁
    · have ih := iteratedLie_of_count_true_eq_one s x (l := tail) (by simpa [tail] using hc)
      rw [show iteratedLie ((false :: tail).map fun b ↦ if b then x else s) =
          ⁅s, iteratedLie (tail.map fun b ↦ if b then x else s)⁆ from rfl,
        show sgnOne (false :: b₂ :: b₃ :: bs) = -sgnOne tail by simp [sgnOne, tail],
        show (false :: b₂ :: b₃ :: bs).length - 1 = (tail.length - 1) + 1 by simp [tail],
        ih, lie_zsmul, ← lie_skew s _, zsmul_neg, ← neg_zsmul]; rfl
    · have hc_tail : tail.count true = 0 := by
        have : tail.count true + 1 = 1 := by simpa [tail] using hc
        omega
      rw [show iteratedLie ((true :: tail).map fun b ↦ if b then x else s) =
          ⁅x, iteratedLie (tail.map fun b ↦ if b then x else s)⁆ from rfl,
        iteratedLie_eq_zero_of_count_true_eq_zero s x (by simp [tail]) hc_tail, lie_zero]
      simp [sgnOne]

private lemma iteratedLie_eq_zero_of_two_le_count_true {L : Type*} [LieRing L] {s x : L} {m : ℕ}
    (hcomm : ∀ j ≤ m, ⁅adRightLie s j x, x⁆ = 0) :
    ∀ {l : List Bool}, l.length ≤ m + 2 → 2 ≤ l.count true →
      iteratedLie (l.map fun b ↦ if b then x else s) = 0
  | [], _, hc => by simp at hc
  | [b], _, hc => by cases b <;> simp at hc
  | [b₁, b₂], _, hc => by cases b₁ <;> cases b₂ <;> simp [iteratedLie] at hc ⊢
  | b₁ :: b₂ :: b₃ :: bs, hlen, hc => by
    let tail := b₂ :: b₃ :: bs
    have htail_len : tail.length ≤ m + 1 := by simpa [tail] using hlen
    cases b₁
    · rw [show iteratedLie ((false :: tail).map fun b ↦ if b then x else s) =
          ⁅s, iteratedLie (tail.map fun b ↦ if b then x else s)⁆ from rfl,
        iteratedLie_eq_zero_of_two_le_count_true hcomm (by omega) (by simpa [tail] using hc),
        lie_zero]
    · have hc_tail : 1 ≤ tail.count true := by
        have : 2 ≤ tail.count true + 1 := by simpa [tail] using hc
        omega
      rw [show iteratedLie ((true :: tail).map fun b ↦ if b then x else s) =
          ⁅x, iteratedLie (tail.map fun b ↦ if b then x else s)⁆ from rfl]
      rcases eq_or_lt_of_le hc_tail with hc1 | hc2
      · rw [iteratedLie_of_count_true_eq_one s x hc1.symm, lie_zsmul, ← lie_skew x _,
          hcomm (tail.length - 1) (by simp [tail] at htail_len ⊢; omega), neg_zero, smul_zero]
      · rw [iteratedLie_eq_zero_of_two_le_count_true hcomm (by omega) hc2, lie_zero]

private def sgnTwo : List Bool → ℤ
  | [] => 0
  | b₁ :: tail => if b₁ then -sgnOne tail else 0

private lemma iteratedLie_length_prime {L : Type*} [LieRing L] {s x : L} {p : ℕ} (hp3 : 3 ≤ p)
    (hcomm : ∀ j ≤ p - 3, ⁅adRightLie s j x, x⁆ = 0) {l : List Bool} (hl : l.length = p) :
    iteratedLie (l.map fun b ↦ if b then x else s) =
      (if l.count true = 1 then sgnOne l else 0) • adRightLie s (p - 1) x +
        (if l.count true = 2 then sgnTwo l else 0) • ⁅adRightLie s (p - 2) x, x⁆ := by
  rcases l with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, bs⟩⟩⟩
  · simp at hl; omega
  · simp at hl; omega
  · simp at hl; omega
  · have htail_len : (b₂ :: b₃ :: bs).length = p - 1 := by simp at hl ⊢; omega
    by_cases hc0 : (b₁ :: b₂ :: b₃ :: bs).count true = 0
    · rw [iteratedLie_eq_zero_of_count_true_eq_zero s x (by simp) hc0]; simp [hc0]
    · by_cases hc1 : (b₁ :: b₂ :: b₃ :: bs).count true = 1
      · rw [iteratedLie_of_count_true_eq_one s x hc1, hl]; simp [hc1]
      · by_cases hc2 : (b₁ :: b₂ :: b₃ :: bs).count true = 2
        · simp only [hc1, ↓reduceIte, zero_zsmul, zero_add]; simp only [hc2, ↓reduceIte]; cases b₁
          · have hc_tail : (b₂ :: b₃ :: bs).count true = 2 := by simpa using hc2
            change ⁅s, iteratedLie ((b₂ :: b₃ :: bs).map fun b ↦ if b then x else s)⁆ = _
            rw [iteratedLie_eq_zero_of_two_le_count_true hcomm (l := b₂ :: b₃ :: bs) (by omega)
              hc_tail.ge, lie_zero]; simp [sgnTwo]
          · have hc_tail : (b₂ :: b₃ :: bs).count true = 1 := by
              have : (b₂ :: b₃ :: bs).count true + 1 = 2 := by simpa using hc2
              omega
            change ⁅x, iteratedLie ((b₂ :: b₃ :: bs).map fun b ↦ if b then x else s)⁆ = _
            rw [iteratedLie_of_count_true_eq_one s x hc_tail, htail_len,
              show p - 1 - 1 = p - 2 by omega, lie_zsmul, ← lie_skew x _, zsmul_neg, ← neg_zsmul]
            rfl
        · have hc3 : 3 ≤ (b₁ :: b₂ :: b₃ :: bs).count true := by omega
          have hc_tail : 2 ≤ (b₂ :: b₃ :: bs).count true := by
            cases b₁
            · have : 3 ≤ (b₂ :: b₃ :: bs).count true := by simpa using hc3
              omega
            · have : 3 ≤ (b₂ :: b₃ :: bs).count true + 1 := by simpa using hc3
              omega
          simp only [hc1, hc2, ↓reduceIte, zero_zsmul, add_zero]
          change ⁅if b₁ then x else s,
            iteratedLie ((b₂ :: b₃ :: bs).map fun b ↦ if b then x else s)⁆ = 0
          rw [iteratedLie_eq_zero_of_two_le_count_true hcomm (l := b₂ :: b₃ :: bs) (by omega)
            hc_tail, lie_zero]

private def lieSym (G : Type*) [Group G] (m : ℕ)
    (z : ↥((⊤ : Subgroup G).lowerCentralSeries m)) : Group.LowerCentralLieRing G :=
  Group.lowerCentralLieOf G m
    ((isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol m z)

private lemma memLcsZero {G : Type*} [Group G] (g : G) :
    g ∈ (⊤ : Subgroup G).lowerCentralSeries 0 := by
  rw [Subgroup.lowerCentralSeries_zero]; exact mem_top g

private def lieSymZero {G : Type*} [Group G] (g : G) : Group.LowerCentralLieRing G :=
  lieSym G 0 ⟨g, memLcsZero g⟩

private lemma lieSym_one (G : Type*) [Group G] (m : ℕ) : lieSym G m 1 = 0 := by simp [lieSym]

private lemma lieSym_mul (G : Type*) [Group G] (m : ℕ)
    (a b : ↥((⊤ : Subgroup G).lowerCentralSeries m)) :
    lieSym G m (a * b) = lieSym G m a + lieSym G m b := by simp [lieSym]

private lemma lieSym_zpow (G : Type*) [Group G] (m : ℕ)
    (a : ↥((⊤ : Subgroup G).lowerCentralSeries m)) (k : ℤ) :
    lieSym G m (a ^ k) = k • lieSym G m a := by simp [lieSym]

private lemma lieSymZero_sq {G : Type*} [Group G] (g : G) :
    lieSymZero (g ^ 2) = (2 : ℤ) • lieSymZero g := by
  rw [lieSymZero, lieSymZero, ← lieSym_zpow]
  exact congrArg (lieSym G 0) (Subtype.ext ((sq g).trans (zpow_two g).symm))

private lemma lieSym_conj (G : Type*) [Group G] (m : ℕ)
    (a : ↥((⊤ : Subgroup G).lowerCentralSeries m)) (g : G) :
    lieSym G m ⟨g * (a : G) * g⁻¹,
      (inferInstance : ((⊤ : Subgroup G).lowerCentralSeries m).Normal).conj_mem _ a.2 g⟩ =
      lieSym G m a := by simp [lieSym]

private lemma lieSym_lie {G : Type*} [Group G] (m n : ℕ)
    (x : ↥((⊤ : Subgroup G).lowerCentralSeries m)) (y : ↥((⊤ : Subgroup G).lowerCentralSeries n)) :
    ⁅lieSym G m x, lieSym G n y⁆ = lieSym G (m + n + 1) ⟨⁅(x : G), (y : G)⁆,
      (isStronglyCentralFiltration_lowerCentralSeries (G := G)).commutatorElement_mem_add_one
        x.2 y.2⟩ := Group.lowerCentralLieOf_lie G m n x y

private lemma lieSym_congr {G : Type*} [Group G] {m m' : ℕ} (hm : m = m') {x y : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries m)
    (hy : y ∈ (⊤ : Subgroup G).lowerCentralSeries m') (hxy : x = y) :
    lieSym G m ⟨x, hx⟩ = lieSym G m' ⟨y, hy⟩ := by subst hm; subst hxy; rfl

private lemma lieSym_eq_zero_iff {G : Type*} [Group G] (m : ℕ)
    (x : ↥((⊤ : Subgroup G).lowerCentralSeries m)) :
    lieSym G m x = 0 ↔ (x : G) ∈ (⊤ : Subgroup G).lowerCentralSeries (m + 1) := by
  rw [lieSym, ← map_zero (Group.lowerCentralLieOf G m),
    (Group.lowerCentralLieOf_injective G m).eq_iff,
    (isStronglyCentralFiltration_lowerCentralSeries (G := G)).gradedSymbol_eq_zero_iff]

private lemma lieSym_blackburnSeq {G : Type*} [Group G] (s x : G) (j : ℕ) :
    lieSym G j ⟨Group.blackburnSeq s x j, Group.blackburnSeq_mem_lowerCentralSeries s x j⟩ =
      adRightLie (lieSymZero s) j (lieSymZero x) := by
  induction j with
  | zero => exact lieSym_congr rfl _ _ (Group.blackburnSeq_zero s x)
  | succ j ih =>
    change _ = ⁅adRightLie (lieSymZero s) j (lieSymZero x), lieSymZero s⁆
    rw [← ih, lieSymZero, lieSym_lie]
    exact lieSym_congr (by omega) _ _ (Group.blackburnSeq_succ s x j)

private lemma lieSym_iteratedCommutator {G : Type*} [Group G] :
    ∀ {l : List G} (hl : 1 ≤ l.length),
      lieSym G (l.length - 1)
          ⟨Group.iteratedCommutator l, Group.iteratedCommutator_mem_lowerCentralSeries hl⟩ =
        iteratedLie (l.map lieSymZero)
  | [], hl => by simp at hl
  | [g], _ => lieSym_congr rfl _ _ (Group.iteratedCommutator_singleton g)
  | g₁ :: g₂ :: gs, _ => by
    let tail := g₂ :: gs; have ih := lieSym_iteratedCommutator (l := tail) (by simp [tail])
    change _ = ⁅lieSymZero g₁, iteratedLie (tail.map lieSymZero)⁆
    rw [← ih, lieSymZero, lieSym_lie]
    exact lieSym_congr (by simp [tail]) _ _ (Group.iteratedCommutator_cons_cons g₁ g₂ gs)

private abbrev FreeCommItem : Type := FreeGroup Bool × List Bool × ℤ

private def evalFreeCommItem (item : FreeCommItem) : FreeGroup Bool :=
  item.1 * Group.iteratedCommutator
    (item.2.1.map fun b ↦ if b then FreeGroup.of true else FreeGroup.of false) ^ item.2.2 * item.1⁻¹

private def itemCoeffE (item : FreeCommItem) : ℤ :=
  item.2.2 * (if item.2.1.count true = 1 then sgnOne item.2.1 else 0)

private def itemCoeffK (item : FreeCommItem) : ℤ :=
  item.2.2 * (if item.2.1.count true = 2 then sgnTwo item.2.1 else 0)

private lemma exists_freeCommItems_of_mem_lowerCentralSeries {p : ℕ} (hp3 : 3 ≤ p)
    {w : FreeGroup Bool} (hw : w ∈ (⊤ : Subgroup (FreeGroup Bool)).lowerCentralSeries (p - 1)) :
    ∃ L : List FreeCommItem,
      (∀ item ∈ L, item.2.1.length = p) ∧ w = (L.map evalFreeCommItem).prod := by
  let X : Set (FreeGroup Bool) := {FreeGroup.of false, FreeGroup.of true}
  have hX_gen : Subgroup.closure X = ⊤ := by
    have hrange : Set.range (FreeGroup.of : Bool → FreeGroup Bool) = X := by
      ext y; simp only [Set.mem_range, X, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨b, hb⟩ ↦ by cases b <;> simp [← hb],
        by rintro (rfl | rfl) <;> [exact ⟨false, rfl⟩; exact ⟨true, rfl⟩]⟩
    rw [← hrange, FreeGroup.closure_range_of]
  rw [Subgroup.lowerCentralSeries_eq_normalClosure_iteratedCommutator hX_gen (p - 1),
    show p - 1 + 1 = p by omega] at hw
  have hinv_list : ∀ L : List FreeCommItem, (∀ item ∈ L, item.2.1.length = p) →
      ∃ L' : List FreeCommItem, (∀ item ∈ L', item.2.1.length = p) ∧
        (L.map evalFreeCommItem).prod⁻¹ = (L'.map evalFreeCommItem).prod := by
    intro L; induction L with
    | nil => exact fun _ ↦ ⟨[], by simp, by simp⟩
    | cons hd tl ih =>
      intro hL; obtain ⟨L', hL', htl⟩ := ih fun item hm ↦ hL item (List.mem_cons_of_mem _ hm)
      refine ⟨L' ++ [(hd.1, hd.2.1, -hd.2.2)], fun item hm ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hm with hm' | hm'
        · exact hL' item hm'
        · rw [List.mem_singleton] at hm'; subst hm'; exact hL hd (List.mem_cons_self ..)
      · rw [List.map_cons, List.prod_cons, mul_inv_rev, htl, List.map_append, List.prod_append,
          List.map_singleton, List.prod_singleton]; congr 1; simp [evalFreeCommItem, mul_assoc]
  let K : Subgroup (FreeGroup Bool) :=
    { carrier := { z | ∃ L : List FreeCommItem,
        (∀ item ∈ L, item.2.1.length = p) ∧ z = (L.map evalFreeCommItem).prod }
      one_mem' := ⟨[], by simp, by simp⟩
      mul_mem' := fun ⟨L₁, hL₁, ha⟩ ⟨L₂, hL₂, hb⟩ ↦
        ⟨L₁ ++ L₂, fun item hm ↦ (List.mem_append.mp hm).elim (hL₁ item) (hL₂ item),
          by rw [List.map_append, List.prod_append, ← ha, ← hb]⟩
      inv_mem' := fun ⟨L, hL, ha⟩ ↦ by subst ha; exact hinv_list L hL }
  have hK_norm : K.Normal := ⟨fun z ⟨L, hL, hz⟩ g ↦ by
    subst hz; refine ⟨L.map fun item ↦ (g * item.1, item.2), fun item hm ↦ ?_, ?_⟩
    · obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hm; exact hL orig horig
    · change MulAut.conj g (L.map evalFreeCommItem).prod = _
      rw [map_list_prod, List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun item _ ↦ by
        simp [MulAut.conj_apply, evalFreeCommItem, mul_assoc])⟩
  have hle : Subgroup.normalClosure {g : FreeGroup Bool | ∃ l : List (FreeGroup Bool),
      l.length = p ∧ (∀ x ∈ l, x ∈ X) ∧ g = Group.iteratedCommutator l} ≤ K := by
    refine Subgroup.normalClosure_le_normal fun g ⟨l, hl, hlX, hg⟩ ↦ ?_
    subst hg
    have hex_bool : ∀ ls : List (FreeGroup Bool), (∀ x ∈ ls, x ∈ X) →
        ∃ bs : List Bool, ls = bs.map fun b ↦ if b then FreeGroup.of true else FreeGroup.of false :=
      fun ls ↦ by
        induction ls with
        | nil => exact fun _ ↦ ⟨[], rfl⟩
        | cons y ys ih =>
          intro hys; obtain ⟨bs, hbs⟩ := ih fun z hz ↦ hys z (List.mem_cons_of_mem _ hz)
          rcases hys y (List.mem_cons_self ..) with rfl | htrue
          · exact ⟨false :: bs, by simp [hbs]⟩
          · rw [Set.mem_singleton_iff.mp htrue]; exact ⟨true :: bs, by simp [hbs]⟩
    obtain ⟨bs, rfl⟩ := hex_bool l hlX; rw [List.length_map] at hl
    exact ⟨[(1, bs, 1)], by simp [hl], by simp [evalFreeCommItem]⟩
  exact hle hw

private lemma lieSym_eval_freeCommItems {H : Type*} [Group H] {p : ℕ} (hp3 : 3 ≤ p)
    (L : List FreeCommItem) (hL_len : ∀ item ∈ L, item.2.1.length = p) {w : FreeGroup Bool}
    (hw : w = (L.map evalFreeCommItem).prod) (s x : H)
    (hcomm : ∀ j, 1 ≤ j → j ≤ p - 3 →
      ⁅Group.blackburnSeq s x j, x⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (j + 2))
    (hmem : FreeGroup.lift (fun b ↦ if b then x else s) w ∈
      (⊤ : Subgroup H).lowerCentralSeries (p - 1)) :
    lieSym H (p - 1) ⟨FreeGroup.lift (fun b ↦ if b then x else s) w, hmem⟩ =
      (L.map itemCoeffE).sum • adRightLie (lieSymZero s) (p - 1) (lieSymZero x) +
        (L.map itemCoeffK).sum •
          ⁅adRightLie (lieSymZero s) (p - 2) (lieSymZero x), lieSymZero x⁆ := by
  let φ : FreeGroup Bool →* H := FreeGroup.lift fun b ↦ if b then x else s
  let sL := lieSymZero s; let xL := lieSymZero x
  have hcomm_lie : ∀ j ≤ p - 3, ⁅adRightLie sL j xL, xL⁆ = 0 := fun j hj ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj1
    · exact lie_self xL
    · rw [show adRightLie sL j xL = _ from (lieSym_blackburnSeq s x j).symm,
        show xL = lieSym H 0 ⟨x, memLcsZero x⟩ from rfl, lieSym_lie]
      exact (lieSym_eq_zero_iff (j + 0 + 1) _).mpr (by simpa using hcomm j hj1 hj)
  have heval_list : ∀ (M : List FreeCommItem), (∀ item ∈ M, item.2.1.length = p) →
      ∃ hmemM : φ (M.map evalFreeCommItem).prod ∈ (⊤ : Subgroup H).lowerCentralSeries (p - 1),
        lieSym H (p - 1) ⟨φ (M.map evalFreeCommItem).prod, hmemM⟩ =
          (M.map itemCoeffE).sum • adRightLie sL (p - 1) xL +
            (M.map itemCoeffK).sum • ⁅adRightLie sL (p - 2) xL, xL⁆ := by
    intro M; induction M with
    | nil =>
      refine fun _ ↦ ⟨by simp, ?_⟩
      rw [show (⟨φ ([].map evalFreeCommItem).prod, _⟩ :
          ↥((⊤ : Subgroup H).lowerCentralSeries (p - 1))) = 1 by ext; simp, lieSym_one]; simp
    | cons item tl ih =>
      intro hM; obtain ⟨htl_mem, ihtl⟩ := ih fun it hit ↦ hM it (List.mem_cons_of_mem _ hit)
      have hitem_len : item.2.1.length = p := hM item (List.mem_cons_self ..)
      let lH : List H := item.2.1.map fun b ↦ if b then x else s
      have hlH_len : lH.length = p := by simp [lH, hitem_len]
      have hu_mem : Group.iteratedCommutator lH ∈ (⊤ : Subgroup H).lowerCentralSeries (p - 1) := by
        simpa [hlH_len] using Group.iteratedCommutator_mem_lowerCentralSeries (l := lH) (by omega)
      have hmap_φ : (item.2.1.map
          ((⇑φ) ∘ fun b ↦ if b then FreeGroup.of true else FreeGroup.of false)) = lH :=
        List.map_congr_left fun b _ ↦ by
          cases b <;> simp [Function.comp, φ, FreeGroup.lift_apply_of]
      have hitem_val : φ (evalFreeCommItem item) =
          φ item.1 * (Group.iteratedCommutator lH) ^ item.2.2 * (φ item.1)⁻¹ := by
        simp only [evalFreeCommItem, map_mul, map_zpow, map_inv, MonoidHom.map_iteratedCommutator,
          List.map_map, hmap_φ]
      have hitem_mem : φ (evalFreeCommItem item) ∈ (⊤ : Subgroup H).lowerCentralSeries (p - 1) := by
        rw [hitem_val]
        exact (inferInstance : ((⊤ : Subgroup H).lowerCentralSeries (p - 1)).Normal).conj_mem _
          (zpow_mem hu_mem item.2.2) (φ item.1)
      have hcons_mem : φ ((item :: tl).map evalFreeCommItem).prod ∈
          (⊤ : Subgroup H).lowerCentralSeries (p - 1) := by
        rw [List.map_cons, List.prod_cons, map_mul]; exact mul_mem hitem_mem htl_mem
      refine ⟨hcons_mem, ?_⟩
      have hu_sym : lieSym H (p - 1) ⟨Group.iteratedCommutator lH, hu_mem⟩ =
          (if item.2.1.count true = 1 then sgnOne item.2.1 else 0) • adRightLie sL (p - 1) xL +
            (if item.2.1.count true = 2 then sgnTwo item.2.1 else 0) •
              ⁅adRightLie sL (p - 2) xL, xL⁆ := by
        have hmap_eq : lH.map lieSymZero = item.2.1.map fun b ↦ if b then xL else sL := by
          rw [List.map_map]; refine List.map_congr_left fun b _ ↦ ?_; cases b <;> rfl
        have h1 := (lieSym_congr (by omega : p - 1 = lH.length - 1) hu_mem
          (Group.iteratedCommutator_mem_lowerCentralSeries (l := lH) (by omega)) rfl).trans
          (lieSym_iteratedCommutator (l := lH) (by omega))
        rw [h1, hmap_eq, iteratedLie_length_prime hp3 hcomm_lie hitem_len]
      have hsub_eq : (⟨φ ((item :: tl).map evalFreeCommItem).prod, hcons_mem⟩ :
          ↥((⊤ : Subgroup H).lowerCentralSeries (p - 1))) =
          ⟨φ (evalFreeCommItem item), hitem_mem⟩ *
            ⟨φ (tl.map evalFreeCommItem).prod, htl_mem⟩ := by ext; simp
      have hconj_eq : (⟨φ (evalFreeCommItem item), hitem_mem⟩ :
          ↥((⊤ : Subgroup H).lowerCentralSeries (p - 1))) =
          ⟨φ item.1 * (((⟨Group.iteratedCommutator lH, hu_mem⟩ :
            ↥((⊤ : Subgroup H).lowerCentralSeries (p - 1))) ^ item.2.2 : _) : H) * (φ item.1)⁻¹,
            (inferInstance : ((⊤ : Subgroup H).lowerCentralSeries (p - 1)).Normal).conj_mem _
              (zpow_mem hu_mem item.2.2) (φ item.1)⟩ := by ext; exact hitem_val
      rw [hsub_eq, lieSym_mul, ihtl, hconj_eq, lieSym_conj, lieSym_zpow, hu_sym, smul_add,
        smul_smul, smul_smul]
      simp only [List.map_cons, List.sum_cons, add_smul, itemCoeffE, itemCoeffK]; abel
  obtain ⟨hmemL, hevalL⟩ := heval_list L hL_len
  exact (lieSym_congr rfl hmem hmemL (congrArg φ hw)).trans hevalL

private lemma hallPetrescu_eval_in_group {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (c : ℕ → FreeGroup Bool)
    (hc_top : ∀ k, 2 ≤ k → k ≤ p →
      c k ∈ (⊤ : Subgroup (FreeGroup Bool)).lowerCentralSeries (k - 1))
    (hhp_free : FreeGroup.of false ^ p * FreeGroup.of true ^ p =
      (FreeGroup.of false * FreeGroup.of true) ^ p *
        ((List.range' 2 (p - 2)).map fun k ↦ c k ^ p.choose k).prod * c p)
    (L : List FreeCommItem) (hL_len : ∀ item ∈ L, item.2.1.length = p)
    (hcp : c p = (L.map evalFreeCommItem).prod)
    {H : Type*} [Group H] (hH_cl : (⊤ : Subgroup H).lowerCentralSeries p = ⊥)
    (hH_pow : ∀ z ∈ (⊤ : Subgroup H).lowerCentralSeries 1, z ^ p = 1)
    {s x : H} (hcomm : ∀ j, 1 ≤ j → j ≤ p - 3 →
      ⁅Group.blackburnSeq s x j, x⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (j + 2)) :
    s ^ p * x ^ p = (s * x) ^ p *
      (Group.blackburnSeq s x (p - 1) ^ (L.map itemCoeffE).sum *
        ⁅Group.blackburnSeq s x (p - 2), x⁆ ^ (L.map itemCoeffK).sum) := by
  let E := (L.map itemCoeffE).sum; let K := (L.map itemCoeffK).sum
  let φH : FreeGroup Bool →* H := FreeGroup.lift fun b ↦ if b then x else s
  have hevalH := congrArg φH hhp_free
  simp only [φH, FreeGroup.lift_apply_of, ↓reduceIte, Bool.false_eq_true, map_mul, map_pow,
    map_list_prod, List.map_map] at hevalH
  have hmidH : ((List.range' 2 (p - 2)).map
      ((fun y ↦ (FreeGroup.lift fun b ↦ if b then x else s) y) ∘
        fun k ↦ c k ^ p.choose k)).prod = 1 := List.prod_eq_one fun z hz ↦ by
    obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.mp hz
    obtain ⟨i, hi_lt, rfl⟩ := List.mem_range'.mp hk_mem
    set k := 2 + 1 * i; obtain ⟨q, hq⟩ := hp.dvd_choose_self (k := k) (by omega) (by omega)
    have hm := Subgroup.mem_map_of_mem φH (hc_top k (by omega) (by omega))
    rw [Subgroup.map_lowerCentralSeries] at hm
    have hck_mem : φH (c k) ∈ (⊤ : Subgroup H).lowerCentralSeries 1 :=
      ((⊤ : Subgroup H).lowerCentralSeries_antitone (by omega : 1 ≤ k - 1))
        (Subgroup.lowerCentralSeries_mono (k - 1) le_top hm)
    dsimp only [Function.comp_apply]; rw [map_pow, hq, pow_mul, hH_pow _ hck_mem, one_pow]
  rw [hmidH, mul_one] at hevalH
  have hcp_mem : φH (c p) ∈ (⊤ : Subgroup H).lowerCentralSeries (p - 1) := by
    have hm := Subgroup.mem_map_of_mem φH (hc_top p (by omega) le_rfl)
    rw [Subgroup.map_lowerCentralSeries] at hm
    exact Subgroup.lowerCentralSeries_mono (p - 1) le_top hm
  have hcomm_mem : ⁅Group.blackburnSeq s x (p - 2), x⁆ ∈
      (⊤ : Subgroup H).lowerCentralSeries (p - 1) := by
    rw [show p - 1 = (p - 2) + 1 by omega, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator
      (Group.blackburnSeq_mem_lowerCentralSeries s x (p - 2)) (Subgroup.mem_top x)
  let rhs := Group.blackburnSeq s x (p - 1) ^ E * ⁅Group.blackburnSeq s x (p - 2), x⁆ ^ K
  have hrhs_mem : rhs ∈ (⊤ : Subgroup H).lowerCentralSeries (p - 1) :=
    mul_mem (zpow_mem (Group.blackburnSeq_mem_lowerCentralSeries s x (p - 1)) E)
      (zpow_mem hcomm_mem K)
  have hlie_cp := lieSym_eval_freeCommItems (by omega) L hL_len hcp s x hcomm hcp_mem
  have hlie_rhs : lieSym H (p - 1) ⟨rhs, hrhs_mem⟩ =
      E • adRightLie (lieSymZero s) (p - 1) (lieSymZero x) +
        K • ⁅adRightLie (lieSymZero s) (p - 2) (lieSymZero x), lieSymZero x⁆ := by
    have h1 : (⟨rhs, hrhs_mem⟩ : ↥((⊤ : Subgroup H).lowerCentralSeries (p - 1))) =
        ⟨Group.blackburnSeq s x (p - 1),
          Group.blackburnSeq_mem_lowerCentralSeries s x (p - 1)⟩ ^ E *
        ⟨⁅Group.blackburnSeq s x (p - 2), x⁆, hcomm_mem⟩ ^ K := by ext; simp [rhs]
    rw [h1, lieSym_mul, lieSym_zpow, lieSym_zpow, lieSym_blackburnSeq]
    change E • adRightLie (lieSymZero s) (p - 1) (lieSymZero x) +
        K • lieSym H (p - 1) ⟨⁅Group.blackburnSeq s x (p - 2), x⁆, hcomm_mem⟩ = _
    congr 2; rw [← lieSym_blackburnSeq s x (p - 2), lieSymZero, lieSym_lie]
    exact lieSym_congr (by omega) _ _ rfl
  have hdiff0 : lieSym H (p - 1) (⟨φH (c p), hcp_mem⟩ * ⟨rhs, hrhs_mem⟩⁻¹) = 0 := by
    have hinv : lieSym H (p - 1) ⟨rhs, hrhs_mem⟩ + lieSym H (p - 1) ⟨rhs, hrhs_mem⟩⁻¹ = 0 := by
      rw [← lieSym_mul, mul_inv_cancel, lieSym_one]
    rw [lieSym_mul, hlie_cp, ← hlie_rhs, hinv]
  have hbot_eq := (lieSym_eq_zero_iff (p - 1) _).mp hdiff0
  rw [show p - 1 + 1 = p by omega, hH_cl, Subgroup.mem_bot] at hbot_eq
  have hcp_eq : φH (c p) = rhs := eq_of_mul_inv_eq_one hbot_eq
  rw [hevalH, hcp_eq]

/-- Hall--Petrescu expansion modulo $\gamma_{p+1}$ in $1$-based notation: in any group $H$ with
$\gamma_p(H) = \bot$ (`0`-indexed) in which every element of $[H, H] = \gamma_1(H)$ has $p$-th
power $1$, and for any $s, x \in H$ satisfying $[x, _j s, x] \in \gamma_{j+2}(H)$ for
$1 \le j \le p - 3$, we have
$s^p x^p = (sx)^p \cdot \mathrm{blackburnSeq}(s, x, p - 1)^E \cdot
  [\mathrm{blackburnSeq}(s, x, p - 2), x]^K$
for universal integers $E, K$ satisfying $p \mid 1 + E$. -/
theorem hallPetrescu_pow_prime_of_lowerCentralSeries_eq_bot
    {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ∃ E K : ℤ, (p : ℤ) ∣ 1 + E ∧
      ∀ {H : Type*} [Group H]
        (_hH_cl : (⊤ : Subgroup H).lowerCentralSeries p = ⊥)
        (_hH_pow : ∀ z ∈ (⊤ : Subgroup H).lowerCentralSeries 1, z ^ p = 1)
        {s x : H}
        (_hcomm : ∀ j, 1 ≤ j → j ≤ p - 3 →
          ⁅Group.blackburnSeq s x j, x⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (j + 2)),
        s ^ p * x ^ p = (s * x) ^ p *
          (Group.blackburnSeq s x (p - 1) ^ E * ⁅Group.blackburnSeq s x (p - 2), x⁆ ^ K) := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc_mem, hhp_free⟩ :=
    Group.exists_hallPetrescu (FreeGroup.of false) (FreeGroup.of true) p
  have hc_top : ∀ k, 2 ≤ k → k ≤ p →
      c k ∈ (⊤ : Subgroup (FreeGroup Bool)).lowerCentralSeries (k - 1) := fun k hk2 hkp ↦
    Subgroup.lowerCentralSeries_mono (k - 1) le_top (hc_mem k hk2 hkp)
  have hsplit_range : List.range' 2 (p - 1) = List.range' 2 (p - 2) ++ [p] := by
    rw [show p - 1 = (p - 2) + 1 by omega, List.range'_concat]
    simp [show 2 + (p - 2) = p by omega]
  rw [hsplit_range, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    Nat.choose_self, pow_one, ← mul_assoc] at hhp_free
  obtain ⟨L, hL_len, hcp⟩ :=
    exists_freeCommItems_of_mem_lowerCentralSeries (by omega) (hc_top p (by omega) le_rfl)
  let E := (L.map itemCoeffE).sum; let K := (L.map itemCoeffK).sum
  have hE_dvd : (p : ℤ) ∣ 1 + E := by
    obtain ⟨hbotW, hpowW, haW, hbW, habW, hcommW, hdvdW⟩ :=
      maximalClassExpPrime_pow_prime_succ_calibration hp2
    let W := MaximalClassExpPrime p (p + 1)
    let aW : W := maximalClassExpPrimeGenA p (p + 1)
    let bW : W := maximalClassExpPrimeGenB p (p + 1)
    have heq := hallPetrescu_eval_in_group hp hp2 c hc_top hhp_free L hL_len hcp
      hbotW hpowW (s := aW) (x := bW)
      fun j _ _ ↦ by dsimp only [aW, bW]; rw [hcommW j]; exact one_mem _
    rw [haW, hbW, one_mul, habW, hcommW (p - 2), one_zpow, mul_one] at heq
    exact hdvdW (1 + E) ((zpow_one_add (Group.blackburnSeq aW bW (p - 1)) E).trans heq.symm)
  exact ⟨E, K, hE_dvd, fun {H} _ hcl hpow {s x} hcomm ↦
    hallPetrescu_eval_in_group hp hp2 c hc_top hhp_free L hL_len hcp hcl hpow hcomm⟩

/-- Section 3 (`maxclassexp.tex:99-148`): every maximal-class $p$-group $P$ of order $p^{p+1}$
with $p > 2$ prime has exact exponent $p^2$. -/
theorem exponent_eq_prime_sq_of_natCard_eq_prime_pow_succ {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {P : Type*} [Group P] (hP : IsMaximalClassPGroup p P) (hcard : Nat.card P = p ^ (p + 1)) :
    Monoid.exponent P = p ^ 2 := by
  have hp : p.Prime := Fact.out; have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have : Group.IsNilpotent P := hP.isNilpotent
  rcases (exponent_dvd_prime_sq_of_le_prime_add_one hp2 hP hcard le_rfl).2 with hexp_p | hexp_sq
  · exfalso
    have hpow : ∀ g : P, g ^ p = 1 := fun g ↦ by
      have h := Monoid.pow_exponent_eq_one g; rwa [hexp_p] at h
    have hclP : (⊤ : Subgroup P).lowerCentralSeries p = ⊥ :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr
        (hP.nilpotencyClass_eq_of_natCard_eq_pow hcard).le
    obtain ⟨E, K, hE_dvd, hHP⟩ := hallPetrescu_pow_prime_of_lowerCentralSeries_eq_bot hp2
    obtain ⟨s, s₁, -, hs₁, -, -, -, hseq, -⟩ :=
      hP.exists_blackburn_generators hp_odd hcard (by omega : 4 ≤ p + 1)
    have hrelP : ∀ x ∈ Group.firstTwoStepCentralizer P,
        E • adRightLie (lieSymZero s) (p - 1) (lieSymZero x) +
          K • ⁅adRightLie (lieSymZero s) (p - 2) (lieSymZero x), lieSymZero x⁆ = 0 := by
      intro x hx
      have hcommP : ∀ j, 1 ≤ j → j ≤ p - 3 →
          ⁅Group.blackburnSeq s x j, x⁆ ∈ (⊤ : Subgroup P).lowerCentralSeries (j + 2) := by
        intro j hj1 _
        have hle := hP.commutator_firstTwoStepCentralizer_lowerCentralSeries_le hp_odd hcard
          (by omega : 4 ≤ p + 1) hj1 (by omega : j ≤ p + 1 - 4)
        rw [Subgroup.commutator_comm] at hle
        exact hle (Subgroup.commutator_mem_commutator
          (Group.blackburnSeq_mem_lowerCentralSeries s x j) hx)
      have heq := hHP hclP (fun z _ ↦ hpow z) hcommP
      rw [hpow s, hpow x, hpow (s * x), one_mul, one_mul] at heq
      have hcomm_mem : ⁅Group.blackburnSeq s x (p - 2), x⁆ ∈
          (⊤ : Subgroup P).lowerCentralSeries (p - 1) := by
        rw [show p - 1 = (p - 2) + 1 by omega, Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator
          (Group.blackburnSeq_mem_lowerCentralSeries s x (p - 2)) (Subgroup.mem_top x)
      have hsub1 : (⟨Group.blackburnSeq s x (p - 1),
            Group.blackburnSeq_mem_lowerCentralSeries s x (p - 1)⟩ :
              ↥((⊤ : Subgroup P).lowerCentralSeries (p - 1))) ^ E *
          ⟨⁅Group.blackburnSeq s x (p - 2), x⁆, hcomm_mem⟩ ^ K = 1 := Subtype.ext heq.symm
      have hlie := congrArg (lieSym P (p - 1)) hsub1
      have hlie_comm : lieSym P (p - 1) ⟨⁅Group.blackburnSeq s x (p - 2), x⁆, hcomm_mem⟩ =
          ⁅adRightLie (lieSymZero s) (p - 2) (lieSymZero x), lieSymZero x⁆ := by
        rw [← lieSym_blackburnSeq s x (p - 2), lieSymZero, lieSym_lie]
        exact lieSym_congr (by omega) _ _ rfl
      rw [lieSym_mul, lieSym_zpow, lieSym_zpow, lieSym_blackburnSeq, hlie_comm, lieSym_one] at hlie
      exact hlie
    let sL := lieSymZero s; let aL := lieSymZero s₁
    let U := adRightLie sL (p - 1) aL; let V := ⁅adRightLie sL (p - 2) aL, aL⁆
    have heq1 : E • U + K • V = 0 := hrelP s₁ hs₁
    have heq2 : (2 * E) • U + (4 * K) • V = 0 := by
      have h2 := hrelP (s₁ ^ 2) (pow_mem hs₁ 2)
      rw [lieSymZero_sq, map_zsmul, map_zsmul, zsmul_lie, lie_zsmul, smul_smul, smul_smul,
        smul_smul, show K * 2 * 2 = 4 * K by ring, show E * 2 = 2 * E by ring] at h2; exact h2
    have h2E_U : (2 * E) • U = 0 := by
      have h4 := congrArg (fun z : Group.LowerCentralLieRing P ↦ (4 : ℤ) • z) heq1
      rw [smul_add, smul_zero, smul_smul, smul_smul] at h4
      have hsub := sub_eq_zero.mpr (h4.trans heq2.symm)
      rw [sub_add_eq_sub_sub, add_sub_right_comm, add_sub_cancel_right, ← sub_smul,
        show 4 * E - 2 * E = 2 * E by ring] at hsub; exact hsub
    have hp_U : (p : ℤ) • U = 0 := by
      change (p : ℤ) • adRightLie sL (p - 1) aL = 0
      rw [← lieSym_blackburnSeq s s₁ (p - 1), ← lieSym_zpow]
      have h1 : (⟨Group.blackburnSeq s s₁ (p - 1),
          Group.blackburnSeq_mem_lowerCentralSeries s s₁ (p - 1)⟩ :
            ↥((⊤ : Subgroup P).lowerCentralSeries (p - 1))) ^ (p : ℤ) = 1 := by
        ext; simp [zpow_natCast, hpow]
      rw [h1, lieSym_one]
    obtain ⟨q, hq⟩ := hE_dvd
    have h2_U : (2 : ℤ) • U = 0 := by
      have hlin : 2 * E = (2 * q) * (p : ℤ) - 2 := by
        rw [show 2 * E = 2 * (1 + E) - 2 by ring, hq]; ring
      rw [hlin, sub_smul, mul_smul, hp_U, smul_zero, zero_sub, neg_eq_zero] at h2E_U; exact h2E_U
    obtain ⟨m, hm⟩ := hp_odd
    have hU_zero : U = 0 := by
      rw [show (p : ℤ) = (m : ℤ) * 2 + 1 by omega, add_smul, one_smul, mul_smul, h2_U,
        smul_zero, zero_add] at hp_U; exact hp_U
    change adRightLie sL (p - 1) aL = 0 at hU_zero
    rw [← lieSym_blackburnSeq s s₁ (p - 1)] at hU_zero
    exact (hseq (p - 1) (by omega) (by omega)).2 ((lieSym_eq_zero_iff (p - 1) _).mp hU_zero)
  · exact hexp_sq

end Papers.arxiv_2607_21041

end
