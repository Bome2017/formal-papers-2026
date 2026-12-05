module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Shao, Mengya Yue, "The unique limit
   subvariety of the max-plus variety and finite basis properties", arXiv:2609.25843,
   https://arxiv.org/abs/2609.25843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25843.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Finite Semirings with a Multiplicative Identity and Unit Adjunction

This module proves that every finite commutative additively idempotent semiring satisfying `eqA`
and possessing a multiplicative identity is finitely based in the constant-free signature `(+, *)`,
with a sharp `|S|`-variable bound on the non-commutative-ai basis identities whenever `|S| > 1`. As
consequences, every finite truncation `Truncation k` is finitely based, `aiVarietyOf (Truncation 2)`
is axiomatized by the short finite basis `sigmaA2`, adjoining a multiplicative identity and additive
least element via `UnitExtension` preserves both `SatisfiesEqA` and membership in `varM`, and every
finite member of `varM` embeds into a finite, finitely based member of `varM`, proved in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.SatisfiesEqA`,
  `Papers.arxiv_2609_25843.satisfiesEqA_iff_satisfiesEquation_eqA`.
- `Papers.arxiv_2609_25843.exists_basis_card_le_of_finite_mulIdentity`,
  `Papers.arxiv_2609_25843.isFinitelyBased_of_finite_mulIdentity`,
  `Papers.arxiv_2609_25843.isFinitelyBasedClass_aiVarietyOf_finite_mulIdentity`,
  `Papers.arxiv_2609_25843.isFinitelyBased_truncation`,
  `Papers.arxiv_2609_25843.isFinitelyBasedClass_aiVarietyOf_truncation`.
- `Papers.arxiv_2609_25843.eqA2Basis1`, `Papers.arxiv_2609_25843.eqA2Basis2`,
  `Papers.arxiv_2609_25843.sigmaA2`, `Papers.arxiv_2609_25843.aiVarietyOf_truncation_two_eq`,
  `Papers.arxiv_2609_25843.isBasisFor_sigmaA2_truncation_two`.
- `Papers.arxiv_2609_25843.UnitExtension`,
  `Papers.arxiv_2609_25843.UnitExtension.ofEmbedding`,
  `Papers.arxiv_2609_25843.isCommMul_of_bundled_mem_varM`,
  `Papers.arxiv_2609_25843.satisfiesEqA_of_bundled_mem_varM`,
  `Papers.arxiv_2609_25843.bundled_unitExtension_mem_varM`,
  `Papers.arxiv_2609_25843.exists_finite_finitelyBased_embedding_of_mem_varM`,
  `Papers.arxiv_2609_25843.exists_finite_finitelyBased_bundled_embedding_of_mem_varM`.

## Source correspondence

- Source file: `SY.tex` (Section 7, lines 670–738):
  - Theorem 7.1 (, lines 671–699): `exists_basis_card_le_of_finite_mulIdentity`,
    `isFinitelyBased_of_finite_mulIdentity`,
    `isFinitelyBasedClass_aiVarietyOf_finite_mulIdentity`.
  - Corollary 7.2 (, lines 700–705): `isFinitelyBased_truncation`,
    `isFinitelyBasedClass_aiVarietyOf_truncation`.
  - Lines 706–711 (`\eqref{A2-basis1}`, `\eqref{A2-basis2}`): `eqA2Basis1`, `eqA2Basis2`,
    `sigmaA2`, `aiVarietyOf_truncation_two_eq`, `isBasisFor_sigmaA2_truncation_two`.
  - Proposition 7.3 (, lines 713–731): `SatisfiesEqA`, `UnitExtension`,
    `UnitExtension.ofEmbedding`, `bundled_unitExtension_mem_varM`.
  - Corollary 7.4 (, lines 732–737):
    `exists_finite_finitelyBased_embedding_of_mem_varM`,
    `exists_finite_finitelyBased_bundled_embedding_of_mem_varM`.

## Formalization Notes

None.
-/

@[expose] public section

universe u
open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Absorption Typeclass `SatisfiesEqA` -/

section SatisfiesEqA

/-- Prop-valued mixin asserting that an additively idempotent semiring satisfies the multiplicative
absorption law `x * y + x = x * y`. -/
class SatisfiesEqA (S : Type*) [AddIdempSemiring S] : Prop where
  /-- Every product absorbs its left factor under addition. -/
  mul_add_left : ∀ x y : S, x * y + x = x * y

/-- `SatisfiesEqA S` is equivalent to modeling the finitary equation `eqA`. -/
theorem satisfiesEqA_iff_satisfiesEquation_eqA {S : Type*} [AddIdempSemiring S] :
    SatisfiesEqA S ↔ SatisfiesEquation S eqA.2.1 eqA.2.2 := by
  rw [satisfiesEquation_eqA_iff]; exact ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- In a commutative ai-semiring with `SatisfiesEqA`, products absorb their right factors under
addition. -/
theorem SatisfiesEqA.mul_add_right {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    [SatisfiesEqA S] (x y : S) : x * y + y = x * y := by
  rw [IsCommMul.mul_comm, SatisfiesEqA.mul_add_left, IsCommMul.mul_comm]

/-- `MaxPlusNat` satisfies `SatisfiesEqA`. -/
instance instSatisfiesEqAMaxPlusNat : SatisfiesEqA MaxPlusNat where
  mul_add_left _ _ := MaxPlusNat.ext (by simp)

/-- Every finite truncation `Truncation k` satisfies `SatisfiesEqA`. -/
instance instSatisfiesEqATruncation (k : ℕ) : SatisfiesEqA (Truncation k) where
  mul_add_left a b := Truncation.ext (Fin.ext (by
    change max (min (a.val.1 + b.val.1) k) a.val.1 = min (a.val.1 + b.val.1) k
    have := a.val.2; omega))

/-- `TR6` satisfies `SatisfiesEqA`. -/
instance instSatisfiesEqATR6 : SatisfiesEqA TR6 :=
  satisfiesEqA_iff_satisfiesEquation_eqA.mpr TR6.satisfies_eqA

end SatisfiesEqA

/-! ### Shared Word-Capping and Variable-Deletion Helpers -/

section WordHelpers

private noncomputable def commWordFinsetToTerm {α : Type*} [LinearOrder α]
    (U : Finset (CommWord α)) (hU : U.Nonempty) : addIdempSemiring.Term α :=
  AddIdempSemiring.termListSum (U.toList.map CommWord.toTerm)
    (by simp [Finset.toList_eq_nil, hU.ne_empty])

private lemma commWordSupport_termListSum_map_toTerm {α : Type*} [LinearOrder α]
    (l : List (CommWord α)) (hl : l ≠ []) :
    commWordSupport (AddIdempSemiring.termListSum (l.map CommWord.toTerm) (by simp [hl])) =
      l.toFinset := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons w ts ih =>
    cases ts with
    | nil => simp
    | cons w₂ ts' =>
      have hmap : ((w :: w₂ :: ts').map (CommWord.toTerm : CommWord α → _)) =
          w.toTerm :: w₂.toTerm :: ts'.map CommWord.toTerm := rfl
      simp_rw [hmap]
      rw [AddIdempSemiring.termListSum_cons_cons, commWordSupport_addTerm,
        CommWord.commWordSupport_toTerm]
      have ih' : commWordSupport (AddIdempSemiring.termListSum
          (w₂.toTerm :: ts'.map CommWord.toTerm) (List.cons_ne_nil _ _)) =
          (w₂ :: ts').toFinset := ih (List.cons_ne_nil _ _)
      rw [ih', List.toFinset_cons, Finset.singleton_union]; simp

private lemma commWordSupport_commWordFinsetToTerm {α : Type*} [LinearOrder α]
    (U : Finset (CommWord α)) (hU : U.Nonempty) :
    commWordSupport (commWordFinsetToTerm U hU) = U := by
  rw [commWordFinsetToTerm, commWordSupport_termListSum_map_toTerm U.toList
    (by simp [Finset.toList_eq_nil, hU.ne_empty])]; ext x; simp

private lemma realize_commWordFinsetToTerm {α S : Type*} [LinearOrder α] [AddIdempSemiring S]
    [IsCommMul S] (U : Finset (CommWord α)) (hU : U.Nonempty) (v : α → S) :
    (commWordFinsetToTerm U hU).realize v =
      AddIdempSemiring.finsetSum U hU (CommWord.eval v) := by
  rw [realize_eq_finsetSum_commWordSupport]
  exact AddIdempSemiring.finsetSum_congr _ _ (commWordSupport_commWordFinsetToTerm U hU)
    fun _ _ ↦ rfl

private lemma powPos_add {M : Type*} [Semigroup M] (x : M) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    powPos x (a + b) = powPos x a * powPos x b := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb) with ⟨d, rfl⟩
  induction d with
  | zero => simp [powPos_succ x ha]
  | succ d ih =>
    rw [show a + (d + 1 + 1) = (a + (d + 1)) + 1 by omega, powPos_succ x (by omega),
      ih (Nat.succ_pos d), powPos_succ x (Nat.succ_pos d), mul_assoc]

private lemma powPos_natLE_of_le {S : Type*} [AddIdempSemiring S]
    (hA : ∀ a b : S, a * b + a = a * b) (x : S) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    AddIdempSemiring.natLE (powPos x a) (powPos x b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact AddIdempSemiring.natLE_refl _
  · rw [show b = a + (b - a) from (Nat.add_sub_of_le hab).symm, powPos_add x ha (by omega),
      AddIdempSemiring.natLE_iff, add_comm]; exact hA _ _

private lemma powPos_eq_of_stab {S : Type*} [Semigroup S] {s : ℕ} (hs : 1 ≤ s)
    (hstab : ∀ x : S, powPos x s = powPos x (s + 1)) (x : S) (m : ℕ) :
    powPos x m = powPos x (min m s) := by
  by_cases hms : m ≤ s
  · rw [Nat.min_eq_left hms]
  · rw [Nat.min_eq_right (by omega)]
    have hge : ∀ d : ℕ, powPos x (s + d) = powPos x s := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih => rw [show s + (d + 1) = (s + d) + 1 by omega, powPos_succ x (by omega), ih,
          ← powPos_succ x hs, ← hstab x]
    rw [show m = s + (m - s) from (Nat.add_sub_of_le (by omega)).symm, hge]

private lemma coe_pow_withOne_eq_powPos {S : Type*} [CommSemigroup S] (x : S) {m : ℕ}
    (hm : 1 ≤ m) : (x : WithOne S) ^ m = ((powPos x m : S) : WithOne S) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm) with ⟨d, rfl⟩
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Nat.succ_eq_add_one] at ih ⊢
    rw [pow_succ, powPos_succ x (Nat.succ_pos d), WithOne.coe_mul, ih (Nat.succ_pos d)]

private lemma multiset_prod_map_eq_fintype_prod {α M : Type*} [Fintype α] [DecidableEq α]
    [CommMonoid M] (m : Multiset α) (f : α → M) :
    (m.map f).prod = ∏ a : α, f a ^ m.count a := by
  induction m using Multiset.induction with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
      ← mul_assoc, ← pow_succ', mul_comm (f x ^ _)]
    have h1 : (x ::ₘ s).count x = s.count x + 1 := Multiset.count_cons_self x s
    rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ f a ^ (x ::ₘ s).count a) (Finset.mem_univ x),
      h1, mul_comm (f x ^ _)]
    refine congrArg (· * f x ^ (s.count x + 1)) (Finset.prod_congr rfl fun a ha ↦ ?_)
    rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase ha)]

private lemma count_sum_replicate {d s : ℕ} (c : Fin d → Fin (s + 1)) (j : Fin d) :
    ((Finset.univ : Finset (Fin d)).sum (fun i ↦ Multiset.replicate (c i).1 i)).count j =
      (c j).1 := by simp [Multiset.count_sum', Multiset.count_replicate]
private def wordOfCounts {d s : ℕ} (c : Fin d → Fin (s + 1)) (hc : ∃ j, 0 < (c j).1) :
    CommWord (Fin d) :=
  ⟨(Finset.univ : Finset (Fin d)).sum (fun i ↦ Multiset.replicate (c i).1 i), by
    obtain ⟨j, hj⟩ := hc; intro h0
    have hcj := count_sum_replicate c j; rw [h0] at hcj; change 0 = (c j).1 at hcj; omega⟩
private def capCommWord {n : ℕ} (s : ℕ) (hs : 1 ≤ s) (w : CommWord (Fin n)) : CommWord (Fin n) :=
  wordOfCounts (fun j ↦ ⟨min (w.count j) s, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
    (by obtain ⟨j, hj⟩ := w.content_nonempty
        have := CommWord.mem_content_iff_count_pos.mp hj; exact ⟨j, by dsimp; omega⟩)

private lemma eval_capCommWord_eq {n s : ℕ} (hs : 1 ≤ s) {R : Type*} [Semigroup R] [IsCommMul R]
    (hstab : ∀ x : R, powPos x s = powPos x (s + 1)) (w : CommWord (Fin n)) (v : Fin n → R) :
    (capCommWord s hs w).eval v = w.eval v := by
  let _ : CommSemigroup R := CommWord.commSemigroupOfIsCommMul
  apply WithOne.coe_injective
  rw [CommWord.eval_def, CommWord.eval_def, WithOne.coe_unone, WithOne.coe_unone,
    multiset_prod_map_eq_fintype_prod, multiset_prod_map_eq_fintype_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcnt : (capCommWord s hs w).count j = min (w.count j) s := count_sum_replicate _ j
  change (v j : WithOne R) ^ (capCommWord s hs w).count j = (v j : WithOne R) ^ w.count j
  rw [hcnt]; rcases Nat.eq_zero_or_pos (w.count j) with h0 | hpos
  · simp [h0]
  · rw [coe_pow_withOne_eq_powPos (v j) (by omega), coe_pow_withOne_eq_powPos (v j) hpos,
      ← powPos_eq_of_stab hs hstab (v j) (w.count j)]

private lemma realize_capCommWord_finset {n s : ℕ} (hs : 1 ≤ s) {R : Type*} [AddIdempSemiring R]
    [IsCommMul R] (hstab : ∀ x : R, powPos x s = powPos x (s + 1))
    (u : addIdempSemiring.Term (Fin n)) (v : Fin n → R) :
    u.realize v = (commWordFinsetToTerm ((commWordSupport u).image (capCommWord s hs))
      ((commWordSupport_nonempty u).image _)).realize v := by
  rw [realize_eq_finsetSum_commWordSupport, realize_commWordFinsetToTerm]
  refine AddIdempSemiring.natLE_antisymm
    ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w hw ↦ ?_)
    ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w' hw' ↦ ?_)
  · rw [← eval_capCommWord_eq hs hstab w v]
    exact AddIdempSemiring.natLE_finsetSum _ _ (Finset.mem_image_of_mem _ hw)
  · rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
    rw [eval_capCommWord_eq hs hstab w v]; exact AddIdempSemiring.natLE_finsetSum _ _ hw

private def cappedWordsFinset (n s : ℕ) : Finset (CommWord (Fin n)) :=
  (Finset.univ.filter fun c : Fin n → Fin (s + 1) ↦ ∃ j : Fin n, 0 < (c j).1).attach.image
    fun c ↦ wordOfCounts c.1 (by have h := c.2; rw [Finset.mem_filter] at h; exact h.2)
private lemma capCommWord_mem_cappedWordsFinset {n s : ℕ} (hs : 1 ≤ s) (w : CommWord (Fin n)) :
    capCommWord s hs w ∈ cappedWordsFinset n s := by
  let c : Fin n → Fin (s + 1) :=
    fun j ↦ ⟨min (w.count j) s, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hc : c ∈ Finset.univ.filter fun c : Fin n → Fin (s + 1) ↦ ∃ j : Fin n, 0 < (c j).1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      obtain ⟨j, hj⟩ := w.content_nonempty
      have := CommWord.mem_content_iff_count_pos.mp hj; exact ⟨j, by dsimp [c]; omega⟩⟩
  exact Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩
private lemma natLE_eval_of_le_multiset {α S : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hA : ∀ a b : S, a * b + a = a * b) {u w : CommWord α} (hle : u.multiset ≤ w.multiset)
    (v : α → S) : AddIdempSemiring.natLE (u.eval v) (w.eval v) := by
  rcases CommWord.isFactorOf_iff_eq_or_exists_mul.mp hle with rfl | ⟨p, rfl⟩
  · exact AddIdempSemiring.natLE_refl _
  · rw [CommWord.eval_mul, AddIdempSemiring.natLE_iff, add_comm]; exact hA _ _
private lemma commWord_eval_eq_monoid_prod {α S : Type*} [CommMonoid S]
    (w : CommWord α) (v : α → S) : w.eval v = (w.multiset.map v).prod := by
  induction w using CommWord.recOnMul with
  | of a => simp
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [CommWord.eval_mul, ih₁, ih₂, ← Multiset.prod_add, ← Multiset.map_add]; rfl

private lemma content_subset_of_nontrivial_mulIdentity {n : ℕ} {R : Type*} [AddIdempSemiring R]
    [IsCommMul R] [Nontrivial R] (hA : ∀ a b : R, a * b + a = a * b) {one : R}
    (hone : ∀ x : R, one * x = x) {u : addIdempSemiring.Term (Fin n)} {q : CommWord (Fin n)}
    (hsat : SatisfiesEquation R u (AddIdempSemiring.addTerm u q.toTerm)) :
    q.content ⊆ u.varFinset := fun x hxq ↦ by
  by_contra hxu
  let instMon : CommMonoid R :=
    { toSemigroup := inferInstance, mul_comm := IsCommMul.mul_comm, one := one, one_mul := hone,
      mul_one := fun z ↦ (IsCommMul.mul_comm z one).trans (hone z) }
  let _ : CommMonoid R := instMon
  have hone_le : ∀ z : R, AddIdempSemiring.natLE one z := fun z ↦ by
    rw [AddIdempSemiring.natLE_iff, add_comm, ← hone z]; exact hA one z
  obtain ⟨a, ha_ne⟩ := exists_ne one
  let vx : Fin n → R := fun j ↦ if j = x then a else one
  have hu_one : u.realize vx = one := by
    rw [realize_eq_finsetSum_commWordSupport]
    refine AddIdempSemiring.natLE_antisymm
      ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w hw ↦ ?_) ?_
    · have hw1 : w.eval vx = one := by
        rw [commWord_eval_eq_monoid_prod]
        refine Multiset.prod_eq_one fun y hy ↦ ?_
        rcases Multiset.mem_map.mp hy with ⟨z, hzw, rfl⟩
        have hzx : z ≠ x := fun hEq ↦ hxu ((varFinset_eq_biUnion_content u).symm ▸
          Finset.mem_biUnion.mpr ⟨w, hw, hEq ▸ CommWord.mem_content.mpr hzw⟩)
        simp [vx, hzx]; rfl
      rw [hw1]
    · obtain ⟨w₀, hw₀⟩ := commWordSupport_nonempty u
      exact AddIdempSemiring.natLE_trans (hone_le _) (AddIdempSemiring.natLE_finsetSum _ _ hw₀)
  have hfac_x : (CommWord.of x).multiset ≤ q.multiset := by
    rw [CommWord.multiset_of]; exact Multiset.singleton_le.mpr (CommWord.mem_content.mp hxq)
  have hq_ge_a : AddIdempSemiring.natLE a (q.eval vx) := by
    simpa [vx] using natLE_eval_of_le_multiset hA hfac_x vx
  have hq_le_one : AddIdempSemiring.natLE (q.eval vx) one := by
    have h := hsat vx
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, hu_one] at h
    exact AddIdempSemiring.natLE_iff.mpr (by rw [add_comm]; exact h.symm)
  exact ha_ne (AddIdempSemiring.natLE_antisymm
    (AddIdempSemiring.natLE_trans hq_ge_a hq_le_one) (hone_le a))

private def restrictWord {α : Type*} [DecidableEq α] (Y : Finset α) (w : CommWord α)
    (hY : (w.content ∩ Y).Nonempty) : CommWord α :=
  ⟨w.multiset.filter (· ∈ Y), by
    obtain ⟨a, ha⟩ := hY; rcases Finset.mem_inter.mp ha with ⟨haw, haY⟩
    exact Multiset.ne_zero_iff_exists_mem.mpr
      ⟨a, Multiset.mem_filter.mpr ⟨CommWord.mem_content.mp haw, haY⟩⟩⟩
private lemma restrictWord_le {α : Type*} [DecidableEq α] (Y : Finset α) (w : CommWord α)
    (hY : (w.content ∩ Y).Nonempty) : (restrictWord Y w hY).multiset ≤ w.multiset :=
  Multiset.filter_le _ _
private lemma restrictWord_content_subset {α : Type*} [DecidableEq α] (Y : Finset α)
    (w : CommWord α) (hY : (w.content ∩ Y).Nonempty) : (restrictWord Y w hY).content ⊆ Y :=
  fun _ ha ↦ (Multiset.mem_filter.mp (CommWord.mem_content.mp ha)).2
private abbrev restrictFinset {n : ℕ} (Y : Finset (Fin n)) (WY : Finset (CommWord (Fin n)))
    (hmem : ∀ w ∈ WY, (w.content ∩ Y).Nonempty) : Finset (CommWord (Fin n)) :=
  WY.attach.image fun w ↦ restrictWord Y w.1 (hmem w.1 w.2)
private lemma restrictWord_eval_and_realize_eq {n : ℕ} {M : Type*} [AddIdempSemiring M]
    [IsCommMul M] (one : M) (hone : ∀ x : M, one * x = x)
    (hone_le : ∀ x : M, AddIdempSemiring.natLE one x) (Y : Finset (Fin n)) (v v' : Fin n → M)
    (hvY : ∀ j ∈ Y, v j = v' j) (hvOut : ∀ j, j ∉ Y → v' j = one) :
    (∀ (w : CommWord (Fin n)) (hwY : (w.content ∩ Y).Nonempty),
      (restrictWord Y w hwY).eval v = w.eval v') ∧
    (∀ (u : addIdempSemiring.Term (Fin n)) (WY : Finset (CommWord (Fin n))) (hWY : WY.Nonempty)
      (hmem : ∀ w ∈ WY, (w.content ∩ Y).Nonempty),
      (∀ w, w ∈ WY ↔ w ∈ commWordSupport u ∧ (w.content ∩ Y).Nonempty) →
      u.realize v' =
        (commWordFinsetToTerm (restrictFinset Y WY hmem) (hWY.attach.image _)).realize v) := by
  let instMon : CommMonoid M :=
    { toSemigroup := inferInstance, mul_comm := IsCommMul.mul_comm, one := one, one_mul := hone,
      mul_one := fun x ↦ (IsCommMul.mul_comm x one).trans (hone x) }
  let _ : CommMonoid M := instMon
  have hword : ∀ (w : CommWord (Fin n)) (hwY : (w.content ∩ Y).Nonempty),
      (restrictWord Y w hwY).eval v = w.eval v' := fun w hwY ↦ by
    rw [commWord_eval_eq_monoid_prod, commWord_eval_eq_monoid_prod,
      multiset_prod_map_eq_fintype_prod, multiset_prod_map_eq_fintype_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change v j ^ (w.multiset.filter (· ∈ Y)).count j = v' j ^ w.count j
    rw [Multiset.count_filter]; by_cases hjY : j ∈ Y
    · simp only [hjY, ↓reduceIte, hvY j hjY]; rfl
    · simp only [hjY, ↓reduceIte, pow_zero, hvOut j hjY]; exact (one_pow (w.count j)).symm
  refine ⟨hword, fun u WY hWY hmem hiff ↦ ?_⟩
  rw [realize_eq_finsetSum_commWordSupport, realize_commWordFinsetToTerm]
  refine AddIdempSemiring.natLE_antisymm
    ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w hw ↦ ?_)
    ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w' hw' ↦ ?_)
  · by_cases hwY : (w.content ∩ Y).Nonempty
    · rw [← hword w hwY]; exact AddIdempSemiring.natLE_finsetSum _ _
        (Finset.mem_image.mpr ⟨⟨w, (hiff w).mpr ⟨hw, hwY⟩⟩, Finset.mem_attach _ _, rfl⟩)
    · have hw1 : w.eval v' = one := by
        rw [commWord_eval_eq_monoid_prod]; refine Multiset.prod_eq_one fun y hy ↦ ?_
        rcases Multiset.mem_map.mp hy with ⟨z, hzw, rfl⟩
        exact hvOut z fun hz ↦ hwY ⟨z, Finset.mem_inter.mpr ⟨CommWord.mem_content.mpr hzw, hz⟩⟩
      obtain ⟨u₀, hu₀⟩ := hWY.attach.image
        (fun w : {x // x ∈ WY} ↦ restrictWord Y w.1 (hmem w.1 w.2))
      rw [hw1]; exact AddIdempSemiring.natLE_trans (hone_le _)
        (AddIdempSemiring.natLE_finsetSum _ _ hu₀)
  · rcases Finset.mem_image.mp hw' with ⟨⟨w, hw⟩, _, rfl⟩
    rw [hword w (hmem w hw)]; exact AddIdempSemiring.natLE_finsetSum _ _ ((hiff w).mp hw).1

end WordHelpers

/-! ### Finite Basis Theorem for Finite Semirings with Multiplicative Identity -/

section FiniteMulIdentity

private def fullLinWord (m : ℕ) (hm : 2 ≤ m) : CommWord (Fin m) :=
  ⟨(Finset.univ : Finset (Fin m)).val, by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    simpa using hne.ne_empty⟩

private def eraseLinWord (m : ℕ) (hm : 2 ≤ m) (i : Fin m) : CommWord (Fin m) :=
  ⟨((Finset.univ : Finset (Fin m)).erase i).val, by
    have hne : ((Finset.univ : Finset (Fin m)).erase i).Nonempty := by
      by_cases h0 : i.1 = 0
      · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, Finset.mem_univ _⟩⟩
        have h1 : (1 : ℕ) = i.1 := congrArg Fin.val hEq; omega
      · refine ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, Finset.mem_univ _⟩⟩
        have h1 : (0 : ℕ) = i.1 := congrArg Fin.val hEq; omega
    obtain ⟨a, ha⟩ := hne; exact Multiset.ne_zero_iff_exists_mem.mpr ⟨a, ha⟩⟩

private lemma eraseLinWord_image_nonempty (m : ℕ) (hm : 2 ≤ m) :
    (Finset.univ.image (eraseLinWord m hm)).Nonempty :=
  ⟨eraseLinWord m hm ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private noncomputable def lengthRedEq (m : ℕ) (hm : 2 ≤ m) : addIdempSemiring.FinEquation :=
  ⟨m, (fullLinWord m hm).toTerm,
    commWordFinsetToTerm (Finset.univ.image (eraseLinWord m hm)) (eraseLinWord_image_nonempty m hm)⟩

private lemma satisfies_lengthRedEq_of_card {S : Type} [AddIdempSemiring S] [IsCommMul S]
    [Finite S] {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card S = m)
    (hA : ∀ a b : S, a * b + a = a * b) {one : S} (hone : ∀ x : S, one * x = x) :
    SatisfiesEquation S (lengthRedEq m hm).2.1 (lengthRedEq m hm).2.2 := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have hfc : Fintype.card S = m := by rwa [← Nat.card_eq_fintype_card]
  let instMon : CommMonoid S :=
    { toSemigroup := inferInstance, mul_comm := IsCommMul.mul_comm, one := one, one_mul := hone,
      mul_one := fun x ↦ (IsCommMul.mul_comm x one).trans (hone x) }
  let _ : CommMonoid S := instMon
  change SatisfiesEquation S (fullLinWord m hm).toTerm
    (commWordFinsetToTerm (Finset.univ.image (eraseLinWord m hm))
      (eraseLinWord_image_nonempty m hm))
  intro v; rw [CommWord.realize_toTerm, realize_commWordFinsetToTerm]
  refine AddIdempSemiring.natLE_antisymm ?_
    ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w hw ↦ ?_)
  · let pref : Fin (m + 1) → S := fun k ↦ (Finset.univ.filter (·.1 < k.1)).prod v
    have hstep : ∀ k : Fin m,
        AddIdempSemiring.natLE (pref ⟨k.1, by omega⟩) (pref ⟨k.1 + 1, by omega⟩) := fun k ↦ by
      have hset : Finset.univ.filter (fun r : Fin m ↦ r.1 < k.1 + 1) =
          insert k (Finset.univ.filter (fun r : Fin m ↦ r.1 < k.1)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hmul : pref ⟨k.1 + 1, by omega⟩ = pref ⟨k.1, by omega⟩ * v k := by
        dsimp [pref]; rw [hset, Finset.prod_insert (by simp), IsCommMul.mul_comm]
      rw [hmul, AddIdempSemiring.natLE_iff, add_comm]; exact hA _ _
    have hmono : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < m + 1),
        AddIdempSemiring.natLE (pref ⟨a, by omega⟩) (pref ⟨b, hb⟩) := by
      intro a b hab hb
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact AddIdempSemiring.natLE_refl _
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact AddIdempSemiring.natLE_refl _
        · exact AddIdempSemiring.natLE_trans
            (ih (Nat.le_of_lt_succ hlt) (by omega)) (hstep ⟨b, by omega⟩)
    obtain ⟨i, j, hij, hpij⟩ := Fintype.exists_ne_map_eq_of_card_lt pref
      (by simp [hfc] : Fintype.card S < Fintype.card (Fin (m + 1)))
    have hex_adj : ∃ k : Fin m, pref ⟨k.1 + 1, by omega⟩ = pref ⟨k.1, by omega⟩ := by
      rcases lt_trichotomy i.1 j.1 with h1 | h2 | h3
      · refine ⟨⟨i.1, by omega⟩, AddIdempSemiring.natLE_antisymm ?_ (hstep ⟨i.1, by omega⟩)⟩
        have hj_eq : pref j = pref ⟨i.1, by omega⟩ := hpij.symm
        exact hj_eq ▸ hmono (i.1 + 1) j.1 h1 j.2
      · exact absurd (Fin.ext h2) hij
      · refine ⟨⟨j.1, by omega⟩, AddIdempSemiring.natLE_antisymm ?_ (hstep ⟨j.1, by omega⟩)⟩
        have hi_eq : pref i = pref ⟨j.1, by omega⟩ := hpij
        exact hi_eq ▸ hmono (j.1 + 1) i.1 h3 i.2
    obtain ⟨k, hk_eq⟩ := hex_adj
    let suff : S := (Finset.univ.filter (fun r : Fin m ↦ k.1 < r.1)).prod v
    have hfull : (fullLinWord m hm).eval v = pref ⟨k.1 + 1, by omega⟩ * suff := by
      rw [commWord_eval_eq_monoid_prod]; change Finset.univ.prod v = _
      have hunion : (Finset.univ : Finset (Fin m)) =
          Finset.univ.filter (fun r : Fin m ↦ r.1 < k.1 + 1) ∪
          Finset.univ.filter (fun r : Fin m ↦ k.1 < r.1) := by
        ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
        exact ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
      conv_lhs => rw [hunion]
      exact Finset.prod_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        rw [Finset.mem_filter] at h1 h2; omega)
    have herase : (eraseLinWord m hm k).eval v = pref ⟨k.1, by omega⟩ * suff := by
      rw [commWord_eval_eq_monoid_prod]; change (Finset.univ.erase k).prod v = _
      have hunion : (Finset.univ : Finset (Fin m)).erase k =
          Finset.univ.filter (fun r : Fin m ↦ r.1 < k.1) ∪
          Finset.univ.filter (fun r : Fin m ↦ k.1 < r.1) := by
        ext r; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
          Finset.mem_filter]
        exact ⟨fun hne ↦ by have : r.1 ≠ k.1 := fun he ↦ hne (Fin.ext he); omega,
          fun h hEq ↦ by subst hEq; rcases h with h | h <;> omega⟩
      conv_lhs => rw [hunion]
      exact Finset.prod_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        rw [Finset.mem_filter] at h1 h2; omega)
    rw [hfull, hk_eq, ← herase]
    exact AddIdempSemiring.natLE_finsetSum _ (CommWord.eval v)
      (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  · rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    exact natLE_eval_of_le_multiset hA (Multiset.erase_le _ _) v

private lemma satisfies_powerStabEq_of_card {S : Type} [AddIdempSemiring S] [Finite S]
    {m : ℕ} (hcard : Nat.card S = m) (hA : ∀ a b : S, a * b + a = a * b) :
    SatisfiesEquation S (powerStabEq m).2.1 (powerStabEq m).2.2 := by
  let _ : Fintype S := Fintype.ofFinite S
  have hfc : Fintype.card S = m := by rwa [← Nat.card_eq_fintype_card]
  rw [satisfiesEquation_powerStabEq_iff]; intro x
  let f : Fin (m + 1) → S := fun i ↦ powPos x (i.1 + 1)
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [hfc])
  dsimp only [f] at hfij
  have hstab_r : ∃ r : ℕ, 1 ≤ r ∧ r ≤ m ∧ powPos x r = powPos x (r + 1) := by
    rcases lt_trichotomy i.1 j.1 with h1 | h2 | h3
    · refine ⟨i.1 + 1, Nat.succ_pos _, by omega, AddIdempSemiring.natLE_antisymm
        (powPos_natLE_of_le hA x (Nat.succ_pos _) (Nat.le_succ _)) ?_⟩
      rw [hfij]; exact powPos_natLE_of_le hA x (by omega) (by omega)
    · exact absurd (Fin.ext h2) hij
    · refine ⟨j.1 + 1, Nat.succ_pos _, by omega, AddIdempSemiring.natLE_antisymm
        (powPos_natLE_of_le hA x (Nat.succ_pos _) (Nat.le_succ _)) ?_⟩
      rw [← hfij]; exact powPos_natLE_of_le hA x (by omega) (by omega)
  obtain ⟨r, hr1, hrm, hr_eq⟩ := hstab_r
  have hge : ∀ k : ℕ, powPos x (r + k) = powPos x r := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show r + (k + 1) = (r + k) + 1 by omega, powPos_succ x (by omega), ih,
        ← powPos_succ x hr1, ← hr_eq]
  rw [show m = r + (m - r) from (Nat.add_sub_of_le hrm).symm, hge,
    show r + (m - r) + 1 = r + (m - r + 1) by omega, hge]

private lemma finUniv_nonempty (m : ℕ) (hm : 2 ≤ m) :
    (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

private lemma lengthRed_split_word {n m : ℕ} (hm : 2 ≤ m) {q : CommWord (Fin n)}
    (hq : m ≤ q.length) :
    ∃ p : Fin m → CommWord (Fin n),
      (∀ i, (p i).length = q.length - 1 ∧ (p i).multiset ≤ q.multiset) ∧
      ∀ (T : Type) [AddIdempSemiring T] [IsCommMul T],
        SatisfiesEquation T (lengthRedEq m hm).2.1 (lengthRedEq m hm).2.2 →
        ∀ v : Fin n → T, q.eval v =
          AddIdempSemiring.finsetSum Finset.univ (finUniv_nonempty m hm)
            (fun i ↦ (p i).eval v) := by
  let l := q.multiset.toList
  have hlen : l.length = q.length := Multiset.length_toList _
  let l₁ := l.take m; let l₂ := l.drop m
  have hl₁_len : l₁.length = m := by simp [l₁, hlen, hq]
  have hl_eq : (l₁ : Multiset (Fin n)) + (l₂ : Multiset (Fin n)) = q.multiset := by
    change ((l₁ ++ l₂ : List (Fin n)) : Multiset (Fin n)) = q.multiset
    rw [List.take_append_drop, Multiset.coe_toList]
  let idx : Fin m → Fin n := fun i ↦ l₁[i.1]'(by omega)
  have hfin_ms : ((List.finRange m : List (Fin m)) : Multiset (Fin m)) =
      (Finset.univ : Finset (Fin m)).val := Multiset.ext.mpr fun j ↦ by
    rw [Multiset.coe_count, List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange j),
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ j)]
  have hl₁_ms : (l₁ : Multiset (Fin n)) = (Finset.univ : Finset (Fin m)).val.map idx := by
    have hofFn : l₁ = List.ofFn idx := List.ext_getElem (by simp [hl₁_len]) fun i _ _ ↦ by
      simp [idx]
    rw [hofFn, List.ofFn_eq_map]; exact congrArg (Multiset.map idx) hfin_ms
  let p : Fin m → CommWord (Fin n) := fun i ↦
    ⟨((eraseLinWord m hm i).multiset.map idx) + (l₂ : Multiset (Fin n)), by
      obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero (eraseLinWord m hm i).2
      exact Multiset.ne_zero_iff_exists_mem.mpr
        ⟨idx j, Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem idx hj))⟩⟩
  refine ⟨p, fun i ↦ ⟨?_, ?_⟩, fun T _ _ hT v ↦ ?_⟩
  · change Multiset.card (((eraseLinWord m hm i).multiset.map idx) + (l₂ : Multiset (Fin n))) =
      q.length - 1
    have hcard_er : Multiset.card (eraseLinWord m hm i).multiset = m - 1 := by
      change ((Finset.univ : Finset (Fin m)).erase i).card = m - 1; simp
    have hl₂_len : l₂.length = q.length - m := by simp [l₂, hlen]
    rw [Multiset.card_add, Multiset.card_map, hcard_er, Multiset.coe_card, hl₂_len]; omega
  · rw [← hl_eq, hl₁_ms]; exact add_le_add_left (Multiset.map_le_map (Multiset.erase_le _ _)) _
  · let w₁ : CommWord (Fin n) := ⟨(l₁ : Multiset (Fin n)), by
      intro h0; have := congrArg Multiset.card h0; simp [hl₁_len] at this; omega⟩
    have hw₁_eval : w₁.eval v = (fullLinWord m hm).eval (v ∘ idx) := by
      let _ : CommSemigroup T := CommWord.commSemigroupOfIsCommMul
      apply WithOne.coe_injective
      rw [CommWord.eval_def, CommWord.eval_def, WithOne.coe_unone, WithOne.coe_unone,
        show w₁.multiset = (fullLinWord m hm).multiset.map idx from hl₁_ms, Multiset.map_map]; rfl
    let w_er : Fin m → CommWord (Fin n) := fun i ↦
      ⟨(eraseLinWord m hm i).multiset.map idx, by
        obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero (eraseLinWord m hm i).2
        exact Multiset.ne_zero_iff_exists_mem.mpr ⟨idx j, Multiset.mem_map_of_mem idx hj⟩⟩
    have hwer_eval : ∀ i : Fin m, (w_er i).eval v = (eraseLinWord m hm i).eval (v ∘ idx) := by
      intro i; let _ : CommSemigroup T := CommWord.commSemigroupOfIsCommMul
      apply WithOne.coe_injective
      rw [CommWord.eval_def, CommWord.eval_def, WithOne.coe_unone, WithOne.coe_unone]
      change (((eraseLinWord m hm i).multiset.map idx).map _).prod = _; rw [Multiset.map_map]; rfl
    change SatisfiesEquation T (fullLinWord m hm).toTerm
      (commWordFinsetToTerm (Finset.univ.image (eraseLinWord m hm))
        (eraseLinWord_image_nonempty m hm)) at hT
    have hred := hT (v ∘ idx); rw [CommWord.realize_toTerm, realize_commWordFinsetToTerm] at hred
    have hw₁_sum : w₁.eval v = AddIdempSemiring.finsetSum Finset.univ
        (finUniv_nonempty m hm) (fun i ↦ (w_er i).eval v) := by
      rw [hw₁_eval, hred]
      refine AddIdempSemiring.natLE_antisymm
        ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun u hu ↦ ?_)
        ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun i _ ↦ ?_)
      · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        rw [← hwer_eval i]; exact AddIdempSemiring.natLE_finsetSum (finUniv_nonempty m hm)
          (fun i ↦ (w_er i).eval v) (Finset.mem_univ i)
      · rw [hwer_eval i]; exact AddIdempSemiring.natLE_finsetSum _ (CommWord.eval (v ∘ idx))
          (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    by_cases hl₂0 : l₂ = []
    · have hqw₁ : q = w₁ := CommWord.ext (by simpa [hl₂0] using hl_eq.symm)
      have hpw : ∀ i, p i = w_er i := fun i ↦ CommWord.ext (by simp [p, w_er, hl₂0])
      rw [hqw₁, hw₁_sum]
      exact AddIdempSemiring.finsetSum_congr (finUniv_nonempty m hm) (finUniv_nonempty m hm) rfl
        fun i _ ↦ by rw [hpw i]
    · let w₂ : CommWord (Fin n) := ⟨(l₂ : Multiset (Fin n)), by simpa using hl₂0⟩
      have hq_mul : q = w₁ * w₂ := CommWord.ext hl_eq.symm
      rw [hq_mul, CommWord.eval_mul, hw₁_sum, AddIdempSemiring.finsetSum_mul]
      exact AddIdempSemiring.finsetSum_congr (finUniv_nonempty m hm) (finUniv_nonempty m hm) rfl
        fun i _ ↦ by rw [← CommWord.eval_mul]; rfl

/-- Every finite nontrivial commutative ai-semiring `S` (`1 < Nat.card S`) satisfying `eqA` and
possessing a multiplicative identity admits a finite equational basis relative to `commAiAxioms`
whose additional identities each involve at most `Nat.card S` variables. -/
theorem exists_basis_card_le_of_finite_mulIdentity {S : Type} [AddIdempSemiring S] [IsCommMul S]
    [Finite S] (hcard : 1 < Nat.card S) (hA : SatisfiesEquation S eqA.2.1 eqA.2.2)
    (hone : ∃ e : S, ∀ x : S, e * x = x) :
    ∃ F : Finset addIdempSemiring.FinEquation,
      (∀ e ∈ F, e.1 ≤ Nat.card S) ∧
      IsBasisFor ((commAiAxioms : Set addIdempSemiring.FinEquation) ∪ F)
        (finEqTheory addIdempSemiring S) := by
  classical
  obtain ⟨one, hone_eq⟩ := hone
  have hcomm_sub : (commAiAxioms : Set addIdempSemiring.FinEquation) =
      (AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) ∪ {mulCommEq} := by
    rw [commAiAxioms_def, Finset.coe_insert, Set.union_comm, Set.singleton_union]
  have hmul_commS : SatisfiesEquation S mulCommEq.2.1 mulCommEq.2.2 := by
    rw [mulCommEq_def]; exact fun v ↦ IsCommMul.mul_comm (v 0) (v 1)
  let m : ℕ := Nat.card S; have hm : 2 ≤ m := hcard; have hm1 : 1 ≤ m := by omega
  let d : ℕ := m - 1; have hd1 : 1 ≤ d := by omega
  have hA' : ∀ a b : S, a * b + a = a * b := (satisfiesEquation_eqA_iff (S := S)).mp hA
  have hS_len := satisfies_lengthRedEq_of_card hm rfl hA' hone_eq
  have hS_pow := satisfies_powerStabEq_of_card rfl hA'
  let CS : Finset (Finset (CommWord (Fin d))) :=
    (cappedWordsFinset d m).powerset.filter Finset.Nonempty
  obtain ⟨gamma, hgamma_vars, hgamma_sat, hgamma_mk⟩ :
      ∃ gamma : Finset addIdempSemiring.FinEquation,
        (∀ e ∈ gamma, e.1 = d) ∧ (∀ e ∈ gamma, SatisfiesEquation S e.2.1 e.2.2) ∧
        (∀ (U₁ U₂ : Finset (CommWord (Fin d))) (hU₁ : U₁ ∈ CS) (hU₂ : U₂ ∈ CS),
          SatisfiesEquation S (commWordFinsetToTerm U₁ (Finset.mem_filter.mp hU₁).2)
            (commWordFinsetToTerm U₂ (Finset.mem_filter.mp hU₂).2) →
          (⟨d, commWordFinsetToTerm U₁ (Finset.mem_filter.mp hU₁).2,
            commWordFinsetToTerm U₂ (Finset.mem_filter.mp hU₂).2⟩ :
            addIdempSemiring.FinEquation) ∈ gamma) :=
    ⟨(CS.attach ×ˢ CS.attach).filter (fun p ↦
        SatisfiesEquation S (commWordFinsetToTerm p.1.1 (Finset.mem_filter.mp p.1.2).2)
          (commWordFinsetToTerm p.2.1 (Finset.mem_filter.mp p.2.2).2)) |>.image
      fun p ↦ ⟨d, commWordFinsetToTerm p.1.1 (Finset.mem_filter.mp p.1.2).2,
        commWordFinsetToTerm p.2.1 (Finset.mem_filter.mp p.2.2).2⟩,
      fun e he ↦ by rcases Finset.mem_image.mp he with ⟨_, _, rfl⟩; rfl,
      fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩; exact (Finset.mem_filter.mp hp).2,
      fun U₁ U₂ hU₁ hU₂ hsat ↦ Finset.mem_image.mpr ⟨(⟨U₁, hU₁⟩, ⟨U₂, hU₂⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
          Finset.mem_attach _ _⟩, hsat⟩, rfl⟩⟩
  let F : Finset addIdempSemiring.FinEquation :=
    insert eqA (insert (powerStabEq m) (insert (lengthRedEq m hm) gamma))
  refine ⟨F, fun e he ↦ ?_, ?_⟩
  · simp only [F, Finset.mem_insert] at he
    rcases he with rfl | rfl | rfl | he
    · change 2 ≤ m; omega
    · change 1 ≤ m; omega
    · exact le_rfl
    · rw [hgamma_vars e he]; omega
  · rw [hcomm_sub, Set.union_assoc]
    refine AddIdempSemiring.isBasisFor_aiAxioms_union_of_aiModels ?_ ?_
    · rintro e (rfl | he)
      · exact hmul_commS
      · have he' : e ∈ F := Finset.mem_coe.mp he
        simp only [F, Finset.mem_insert] at he'
        rcases he' with rfl | rfl | rfl | he'
        · exact hA
        · exact hS_pow
        · exact hS_len
        · exact hgamma_sat e he'
    · intro e heS T _ hTF
      let _ : IsCommMul T := ⟨fun a b ↦ by
        have hmc := hTF mulCommEq (Or.inl rfl); rw [mulCommEq_def] at hmc; exact hmc ![a, b]⟩
      have hAT : ∀ a b : T, a * b + a = a * b := (satisfiesEquation_eqA_iff (S := T)).mp
        (hTF eqA (Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))))
      have hpowT : ∀ x : T, powPos x m = powPos x (m + 1) :=
        (satisfiesEquation_powerStabEq_iff m).mp (hTF (powerStabEq m)
          (Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
      have hlenT := hTF (lengthRedEq m hm) (Or.inr (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
      have hpowS := (satisfiesEquation_powerStabEq_iff m).mp hS_pow
      have hd_id : ∀ t₁ t₂ : addIdempSemiring.Term (Fin d),
          SatisfiesEquation S t₁ t₂ → SatisfiesEquation T t₁ t₂ := fun t₁ t₂ hSt ↦ by
        let U₁ := (commWordSupport t₁).image (capCommWord m hm1)
        let U₂ := (commWordSupport t₂).image (capCommWord m hm1)
        have hU₁ : U₁ ∈ CS := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun w hw ↦ by
          rcases Finset.mem_image.mp hw with ⟨w₀, _, rfl⟩
          exact capCommWord_mem_cappedWordsFinset hm1 w₀, (commWordSupport_nonempty t₁).image _⟩
        have hU₂ : U₂ ∈ CS := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun w hw ↦ by
          rcases Finset.mem_image.mp hw with ⟨w₀, _, rfl⟩
          exact capCommWord_mem_cappedWordsFinset hm1 w₀, (commWordSupport_nonempty t₂).image _⟩
        have hS_cap : SatisfiesEquation S
            (commWordFinsetToTerm U₁ (Finset.mem_filter.mp hU₁).2)
            (commWordFinsetToTerm U₂ (Finset.mem_filter.mp hU₂).2) := fun v ↦ by
          rw [← realize_capCommWord_finset hm1 hpowS t₁ v,
            ← realize_capCommWord_finset hm1 hpowS t₂ v]; exact hSt v
        have hmem_F : (⟨d, commWordFinsetToTerm U₁ (Finset.mem_filter.mp hU₁).2,
            commWordFinsetToTerm U₂ (Finset.mem_filter.mp hU₂).2⟩ :
            addIdempSemiring.FinEquation) ∈ F :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (hgamma_mk U₁ U₂ hU₁ hU₂ hS_cap)))
        have hT_cap := hTF _ (Or.inr (Finset.mem_coe.mpr hmem_F))
        intro v; rw [realize_capCommWord_finset hm1 hpowT t₁ v,
          realize_capCommWord_finset hm1 hpowT t₂ v]; exact hT_cap v
      rcases e with ⟨n, t₁, t₂⟩
      change SatisfiesEquation S t₁ t₂ at heS; change SatisfiesEquation T t₁ t₂
      rw [satisfiesEquation_iff_forall_commWordSupport_absorb] at heS ⊢
      have habs : ∀ (k : ℕ) (u : addIdempSemiring.Term (Fin n)) (q : CommWord (Fin n)),
          q.length ≤ k → SatisfiesEquation S u (AddIdempSemiring.addTerm u q.toTerm) →
          SatisfiesEquation T u (AddIdempSemiring.addTerm u q.toTerm) := fun k ↦ by
        induction k with
        | zero => intro _ q hq; have := q.one_le_length; omega
        | succ k ih =>
          intro u q hqk hSuq
          by_cases hqm : m ≤ q.length
          · obtain ⟨p, hp_len, hp_sum⟩ := lengthRed_split_word hm hqm
            have hTp : ∀ i : Fin m,
                SatisfiesEquation T u (AddIdempSemiring.addTerm u (p i).toTerm) := fun i ↦ by
              refine ih u (p i) (by have := (hp_len i).1; omega) fun vS ↦ ?_
              have hle_q := natLE_eval_of_le_multiset hA' (hp_len i).2 vS
              have hq_u : AddIdempSemiring.natLE (q.eval vS) (u.realize vS) := by
                have h := hSuq vS
                rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm] at h
                exact AddIdempSemiring.natLE_iff.mpr (by rw [add_comm]; exact h.symm)
              rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm]
              exact AddIdempSemiring.natLE_iff.mp (AddIdempSemiring.natLE_trans hle_q hq_u)
            intro vT
            rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, hp_sum T hlenT vT,
              eq_comm, add_comm, ← AddIdempSemiring.natLE_iff,
              AddIdempSemiring.finsetSum_natLE_iff]
            intro i _; have hi := hTp i vT
            rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm] at hi
            exact AddIdempSemiring.natLE_iff.mpr (by rw [add_comm]; exact hi.symm)
          · have hq_le_d : q.length ≤ d := by omega
            have hone_le : ∀ x : S, AddIdempSemiring.natLE one x := fun x ↦ by
              rw [AddIdempSemiring.natLE_iff, add_comm, ← hone_eq x]; exact hA' one x
            have _ : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp hcard
            have hnot_sub : q.content ⊆ u.varFinset :=
              content_subset_of_nontrivial_mulIdentity hA' hone_eq hSuq
            let Y := q.content
            let WY := (commWordSupport u).filter fun w ↦ (w.content ∩ Y).Nonempty
            have hWY_iff : ∀ w, w ∈ WY ↔ w ∈ commWordSupport u ∧ (w.content ∩ Y).Nonempty :=
              fun _ ↦ Finset.mem_filter
            have hWY_mem : ∀ w ∈ WY, (w.content ∩ Y).Nonempty := fun w hw ↦ (hWY_iff w).mp hw |>.2
            have hWY_ne : WY.Nonempty := by
              obtain ⟨x, hxY⟩ := q.content_nonempty
              obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp
                ((varFinset_eq_biUnion_content u) ▸ hnot_sub hxY)
              exact ⟨w, (hWY_iff w).mpr ⟨hw, ⟨x, Finset.mem_inter.mpr ⟨hxw, hxY⟩⟩⟩⟩
            let vTerm := commWordFinsetToTerm (restrictFinset Y WY hWY_mem)
              (hWY_ne.attach.image _)
            have hS_v : SatisfiesEquation S vTerm (AddIdempSemiring.addTerm vTerm q.toTerm) := by
              intro val
              let val' : Fin n → S := fun j ↦ if j ∈ Y then val j else one
              have hrest := restrictWord_eval_and_realize_eq one hone_eq hone_le Y val val'
                (fun j hj ↦ by simp [val', hj]) (fun j hj ↦ by simp [val', hj])
              have hqY : (q.content ∩ Y).Nonempty := by simpa [Y] using q.content_nonempty
              have hqr : restrictWord Y q hqY = q := CommWord.ext
                (Multiset.filter_eq_self.mpr fun j hj ↦ CommWord.mem_content.mpr hj)
              have hq_eq : q.eval val = q.eval val' := by simpa [hqr] using hrest.1 q hqY
              have hu_eq : u.realize val' = vTerm.realize val :=
                hrest.2 u WY hWY_ne hWY_mem hWY_iff
              have h := hSuq val'
              rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, hu_eq, ← hq_eq] at h
              rwa [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm]
            have hY_card : Y.card ≤ d := (Multiset.toFinset_card_le q.multiset).trans hq_le_d
            let eY : Fin Y.card ≃ Y := Y.equivFin.symm
            obtain ⟨j₀, _⟩ := q.content_nonempty
            let toFinD : Fin n → Fin d := fun j ↦
              if hj : j ∈ Y then ⟨(eY.symm ⟨j, hj⟩).1, by have := (eY.symm ⟨j, hj⟩).2; omega⟩
              else ⟨0, hd1⟩
            let fromFinD : Fin d → Fin n := fun i ↦
              if hi : i.1 < Y.card then (eY ⟨i.1, hi⟩).1 else j₀
            have hretr : ∀ j ∈ Y, fromFinD (toFinD j) = j := fun j hj ↦ by
              have hto : toFinD j =
                  ⟨(eY.symm ⟨j, hj⟩).1, by have := (eY.symm ⟨j, hj⟩).2; omega⟩ := by
                dsimp only [toFinD]; split_ifs; rfl
              have hlt : (eY.symm ⟨j, hj⟩).1 < Y.card := (eY.symm ⟨j, hj⟩).2
              rw [hto]; dsimp only [fromFinD]; split_ifs
              exact congrArg Subtype.val (eY.apply_symm_apply ⟨j, hj⟩)
            have hvTerm_vars : vTerm.varFinset ⊆ Y := by
              rw [varFinset_eq_biUnion_content, commWordSupport_commWordFinsetToTerm]
              refine Finset.biUnion_subset.mpr fun u' hu' ↦ ?_
              rcases Finset.mem_image.mp hu' with ⟨⟨w, _⟩, _, rfl⟩
              exact restrictWord_content_subset Y w _
            have hq_vars : q.toTerm.varFinset ⊆ Y := by
              rw [varFinset_eq_biUnion_content, CommWord.commWordSupport_toTerm,
                Finset.singleton_biUnion]
            have hvq_vars : (AddIdempSemiring.addTerm vTerm q.toTerm).varFinset ⊆ Y :=
              AddIdempSemiring.varFinset_addTerm vTerm q.toTerm ▸
                Finset.union_subset hvTerm_vars hq_vars
            have hTd_rel := hd_id (vTerm.relabel toFinD)
              ((AddIdempSemiring.addTerm vTerm q.toTerm).relabel toFinD) fun vd ↦ by
                rw [Term.realize_relabel, Term.realize_relabel]; exact hS_v (vd ∘ toFinD)
            intro vT
            have hvT_eq : ∀ (t : addIdempSemiring.Term (Fin n)), t.varFinset ⊆ Y →
                (t.relabel toFinD).realize (vT ∘ fromFinD) = t.realize vT := fun t htY ↦ by
              rw [Term.realize_relabel]
              induction t using AddIdempSemiring.term_ind with
              | var j => exact congrArg vT (hretr j (htY (by simp [Term.varFinset])))
              | add a b iha ihb =>
                rw [AddIdempSemiring.varFinset_addTerm, Finset.union_subset_iff] at htY
                simp [iha htY.1, ihb htY.2]
              | mul a b iha ihb =>
                rw [AddIdempSemiring.varFinset_mulTerm, Finset.union_subset_iff] at htY
                simp [iha htY.1, ihb htY.2]
            have hTv := hTd_rel (vT ∘ fromFinD)
            rw [hvT_eq vTerm hvTerm_vars, hvT_eq _ hvq_vars,
              AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm] at hTv
            have hq_le_v : AddIdempSemiring.natLE (q.eval vT) (vTerm.realize vT) :=
              AddIdempSemiring.natLE_iff.mpr (by rw [add_comm]; exact hTv.symm)
            have hv_le_u : AddIdempSemiring.natLE (vTerm.realize vT) (u.realize vT) := by
              rw [realize_commWordFinsetToTerm, realize_eq_finsetSum_commWordSupport,
                AddIdempSemiring.finsetSum_natLE_iff]
              intro u' hu'; rcases Finset.mem_image.mp hu' with ⟨⟨w, hw⟩, _, rfl⟩
              exact AddIdempSemiring.natLE_trans
                (natLE_eval_of_le_multiset hAT (restrictWord_le Y w _) vT)
                (AddIdempSemiring.natLE_finsetSum _ _ ((hWY_iff w).mp hw).1)
            rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
              ← AddIdempSemiring.natLE_iff]
            exact AddIdempSemiring.natLE_trans hq_le_v hv_le_u
      exact ⟨fun w hw ↦ habs w.length t₁ w le_rfl (heS.1 w hw),
        fun w hw ↦ habs w.length t₂ w le_rfl (heS.2 w hw)⟩

/-- Every finite commutative ai-semiring satisfying `eqA` and possessing a multiplicative identity
is finitely based. -/
theorem isFinitelyBased_of_finite_mulIdentity {S : Type} [AddIdempSemiring S] [IsCommMul S]
    [Finite S] (hA : SatisfiesEquation S eqA.2.1 eqA.2.2) (hone : ∃ e : S, ∀ x : S, e * x = x) :
    IsFinitelyBased addIdempSemiring S := by
  classical
  have ⟨one, _⟩ := hone; have _ : Nonempty S := ⟨one⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.card_pos (α := S))) with hcard1 | hcard2
  · have _ : Subsingleton S := Finite.card_le_one_iff_subsingleton.mp hcard1.symm.le
    let eqTriv : addIdempSemiring.FinEquation := ⟨2, .var 0, .var 1⟩
    refine ⟨AddIdempSemiring.aiAxioms ∪ {eqTriv}, ?_⟩
    rw [Finset.coe_union, Finset.coe_singleton]
    refine AddIdempSemiring.isBasisFor_aiAxioms_union_of_aiModels
      (fun e he ↦ by rw [Set.mem_singleton_iff.mp he]; exact fun _ ↦ Subsingleton.elim _ _)
      fun e _ T _ hT ↦ ?_
    have _ : Subsingleton T := ⟨fun a b ↦ hT eqTriv (Set.mem_singleton _) ![a, b]⟩
    exact fun _ ↦ Subsingleton.elim _ _
  · obtain ⟨F, _, hF⟩ := exists_basis_card_le_of_finite_mulIdentity hcard2 hA hone
    exact ⟨commAiAxioms ∪ F, by simpa [Finset.coe_union] using hF⟩

/-- The variety generated by any finite commutative ai-semiring satisfying `eqA` and possessing a
multiplicative identity is finitely based. -/
theorem isFinitelyBasedClass_aiVarietyOf_finite_mulIdentity {S : Type} [AddIdempSemiring S]
    [IsCommMul S] [Finite S] (hA : SatisfiesEquation S eqA.2.1 eqA.2.2)
    (hone : ∃ e : S, ∀ x : S, e * x = x) : IsFinitelyBasedClass (aiVarietyOf S : AiClass) := by
  rw [coe_aiVarietyOf, ← AddIdempSemiring.isFinitelyBased_iff_isFinitelyBasedClass_variety]
  exact isFinitelyBased_of_finite_mulIdentity hA hone

/-- Every finite truncation `Truncation k` is finitely based. -/
theorem isFinitelyBased_truncation (k : ℕ) : IsFinitelyBased addIdempSemiring (Truncation k) :=
  isFinitelyBased_of_finite_mulIdentity (satisfiesEqA_iff_satisfiesEquation_eqA.mp inferInstance)
    ⟨Truncation.zero k, Truncation.zero_mul k⟩

/-- For every `k : ℕ`, the variety `aiVarietyOf (Truncation k)` is finitely based. -/
theorem isFinitelyBasedClass_aiVarietyOf_truncation (k : ℕ) :
    IsFinitelyBasedClass (aiVarietyOf (Truncation k) : AiClass) :=
  isFinitelyBasedClass_aiVarietyOf_finite_mulIdentity
    (satisfiesEqA_iff_satisfiesEquation_eqA.mp inferInstance)
    ⟨Truncation.zero k, Truncation.zero_mul k⟩

end FiniteMulIdentity

/-! ### Short Finite Basis for `Truncation 2` -/

section ShortBasisTruncationTwo

/-- Defining identity `xy + y^2 ≈ x + y^2` of `Truncation 2` in arity `2`. -/
def eqA2Basis1 : addIdempSemiring.FinEquation :=
  ⟨2, AddIdempSemiring.addTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1))
    (powPosTerm (.var 1) 2), AddIdempSemiring.addTerm (.var 0) (powPosTerm (.var 1) 2)⟩
/-- Definitional equality for `eqA2Basis1`. -/
theorem eqA2Basis1_def :
    eqA2Basis1 = ⟨2, AddIdempSemiring.addTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1))
      (powPosTerm (.var 1) 2), AddIdempSemiring.addTerm (.var 0) (powPosTerm (.var 1) 2)⟩ := rfl
/-- Semantic characterization of `eqA2Basis1`. -/
theorem satisfiesEquation_eqA2Basis1_iff {S : Type*} [AddIdempSemiring S] :
    SatisfiesEquation S eqA2Basis1.2.1 eqA2Basis1.2.2 ↔ ∀ x y : S, x * y + y * y = x + y * y := by
  refine ⟨fun h x y ↦ by simpa [eqA2Basis1_def] using h (![x, y] : Fin 2 → S), fun h ↦ ?_⟩
  rw [satisfiesEquation_iff]; change ∀ v : Fin 2 → S, _
  intro v; simpa [eqA2Basis1_def] using h (v 0) (v 1)

/-- Defining identity `(xy)z ≈ xy + yz + xz` of `Truncation 2` in arity `3`. -/
def eqA2Basis2 : addIdempSemiring.FinEquation :=
  ⟨3, AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 2),
    AddIdempSemiring.addTerm (AddIdempSemiring.addTerm
      (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (AddIdempSemiring.mulTerm (.var 1) (.var 2)))
      (AddIdempSemiring.mulTerm (.var 0) (.var 2))⟩
/-- Definitional equality for `eqA2Basis2`. -/
theorem eqA2Basis2_def :
    eqA2Basis2 = ⟨3, AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 2),
      AddIdempSemiring.addTerm (AddIdempSemiring.addTerm
        (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (AddIdempSemiring.mulTerm (.var 1) (.var 2)))
        (AddIdempSemiring.mulTerm (.var 0) (.var 2))⟩ := rfl
/-- Semantic characterization of `eqA2Basis2`. -/
theorem satisfiesEquation_eqA2Basis2_iff {S : Type*} [AddIdempSemiring S] :
    SatisfiesEquation S eqA2Basis2.2.1 eqA2Basis2.2.2 ↔
      ∀ x y z : S, x * y * z = x * y + y * z + x * z := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · simpa only [eqA2Basis2_def, AddIdempSemiring.realize_addTerm,
      AddIdempSemiring.realize_mulTerm, Term.realize_var, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] using h (![x, y, z] : Fin 3 → S)
  · rw [satisfiesEquation_iff]; change ∀ v : Fin 3 → S, _
    intro v; simp only [eqA2Basis2_def, AddIdempSemiring.realize_addTerm,
      AddIdempSemiring.realize_mulTerm, Term.realize_var]; exact h (v 0) (v 1) (v 2)

/-- Short finite equational basis `sigmaA2` for `Truncation 2`. -/
def sigmaA2 : Finset addIdempSemiring.FinEquation :=
  insert eqA (insert eqA2Basis1 (insert eqA2Basis2 commAiAxioms))
/-- Definitional equality for `sigmaA2`. -/
theorem sigmaA2_def :
    sigmaA2 = insert eqA (insert eqA2Basis1 (insert eqA2Basis2 commAiAxioms)) := rfl

private lemma trunc2_val_eval_commWord {k : ℕ} (v : Fin k → Truncation 2) (w : CommWord (Fin k)) :
    (w.eval v).val.1 = min (∑ z : Fin k, w.count z * (v z).val.1) 2 := by
  let vN : Fin k → MaxPlusNat := fun z ↦ ⟨(v z).val.1⟩
  have hv : (Truncation.ofMaxPlusHom 2 ∘ vN) = v := funext fun z ↦
    Truncation.ext (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ (v z).val.2)))
  calc
    (w.eval v).val.1 = (w.toTerm.realize (Truncation.ofMaxPlusHom 2 ∘ vN)).val.1 := by
      rw [hv, CommWord.realize_toTerm]
    _ = (Truncation.ofMaxPlusHom 2 (w.toTerm.realize vN)).val.1 := by
      rw [HomClass.realize_term (Truncation.ofMaxPlusHom 2)]
    _ = min (w.eval vN).val 2 := by rw [Truncation.val_ofMaxPlusHom, CommWord.realize_toTerm]
    _ = min (∑ z : Fin k, w.count z * (v z).val.1) 2 := by
      rw [MaxPlusNat.val_eval_commWord_fintype]
private lemma trunc2_val_finsetSum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → Truncation 2) :
    (AddIdempSemiring.finsetSum s hs f).val.1 = s.sup' hs (fun i ↦ (f i).val.1) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp [AddIdempSemiring.finsetSum_singleton]
  | cons a s' _ hs' ih =>
    simp_rw [Finset.cons_eq_insert]
    rw [AddIdempSemiring.finsetSum_insert hs', Truncation.val_add, ih, Finset.sup'_insert hs']
private lemma pair_isFactorOf_of_counts {k : ℕ} {w : CommWord (Fin k)} {x y : Fin k}
    (h : (x = y ∧ 2 ≤ w.count x) ∨ (x ≠ y ∧ 1 ≤ w.count x ∧ 1 ≤ w.count y)) :
    (CommWord.of x * CommWord.of y).IsFactorOf w := by
  rw [CommWord.isFactorOf_iff_forall_count_le]; intro z
  rcases h with ⟨rfl, _⟩ | ⟨_, _, _⟩
  · by_cases hxz : x = z <;> simp_all
  · by_cases hxz : x = z <;> by_cases hyz : y = z <;> simp_all

private lemma satisfies_of_sigmaA2 {B : Bundled.{0} addIdempSemiring.Structure}
    (hcomm : B ∈ modelsFinEquations.{0, 0, 0}
      (commAiAxioms : Set addIdempSemiring.FinEquation))
    (hA : SatisfiesEquation B eqA.2.1 eqA.2.2)
    (h1 : SatisfiesEquation B eqA2Basis1.2.1 eqA2Basis1.2.2)
    (h2 : SatisfiesEquation B eqA2Basis2.2.1 eqA2Basis2.2.2)
    {k : ℕ} {t₁ t₂ : addIdempSemiring.Term (Fin k)}
    (hT2 : SatisfiesEquation (Truncation 2) t₁ t₂) :
    SatisfiesEquation B t₁ t₂ := by
  rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
  rcases B with ⟨β, str⟩
  dsimp only at inst1 inst2 hstr hsemi hA h1 h2; subst hstr
  let _ := inst1
  let _ := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
  let _ := AddIdempSemiring.toStructure (S := β)
  let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
  have h1' : ∀ x y : β, x * y + y * y = x + y * y :=
    (satisfiesEquation_eqA2Basis1_iff (S := β)).mp h1
  have h2' : ∀ x y z : β, x * y * z = x * y + y * z + x * z :=
    (satisfiesEquation_eqA2Basis2_iff (S := β)).mp h2
  let one2 : Truncation 2 := ⟨⟨1, by decide⟩⟩
  have _ : Nontrivial (Truncation 2) := ⟨Truncation.zero 2, Truncation.top 2, by decide⟩
  have hv1_eval : ∀ (a : Fin k) (w : CommWord (Fin k)),
      (w.eval (fun z ↦ if z = a then one2 else Truncation.zero 2)).val.1 = min (w.count a) 2 :=
    fun a w ↦ by
      rw [trunc2_val_eval_commWord]; congr 1
      have hite : ∀ z : Fin k, (if z = a then one2 else Truncation.zero 2).val.1 =
          if z = a then 1 else 0 := fun z ↦ by split_ifs <;> rfl
      simp [hite]
  have h_abs : ∀ (u : addIdempSemiring.Term (Fin k)) (q : CommWord (Fin k)),
      SatisfiesEquation (Truncation 2) u (AddIdempSemiring.addTerm u q.toTerm) →
      SatisfiesEquation β u (AddIdempSemiring.addTerm u q.toTerm) := by
    intro u q hT2q
    have hq_sub : q.content ⊆ u.varFinset :=
      content_subset_of_nontrivial_mulIdentity SatisfiesEqA.mul_add_left (Truncation.zero_mul 2)
        hT2q
    have hfac_u : ∀ {x y : Fin k} {w : CommWord (Fin k)} (hw : w ∈ commWordSupport u)
        (hf : (CommWord.of x * CommWord.of y).IsFactorOf w) (v : Fin k → β),
        AddIdempSemiring.natLE (v x * v y) (u.realize v) := fun {x y w} hw hf v ↦ by
      have hs := satisfiesEquation_factor_absorb hA hf v
      rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, CommWord.realize_toTerm,
        CommWord.eval_mul, CommWord.eval_of, CommWord.eval_of, eq_comm, add_comm] at hs
      refine AddIdempSemiring.natLE_trans (AddIdempSemiring.natLE_iff.mpr hs) ?_
      rw [realize_eq_finsetSum_commWordSupport]
      exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) _ hw
    have h_var_u : ∀ z : Fin k, z ∈ u.varFinset → ∀ v : Fin k → β,
        AddIdempSemiring.natLE (v z) (u.realize v) := fun z hz v ↦ by
      obtain ⟨w', hw', hzw'⟩ := Finset.mem_biUnion.mp ((varFinset_eq_biUnion_content u) ▸ hz)
      have hf : (CommWord.of z).IsFactorOf w' := by
        rw [CommWord.isFactorOf_iff_forall_count_le]
        intro t; by_cases ht : t = z
        · subst ht; simpa using Nat.succ_le_of_lt (CommWord.mem_content_iff_count_pos.mp hzw')
        · simp [Ne.symm ht]
      have hs := satisfiesEquation_factor_absorb hA hf v
      rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, CommWord.realize_toTerm,
        CommWord.eval_of, eq_comm, add_comm, ← AddIdempSemiring.natLE_iff] at hs
      refine AddIdempSemiring.natLE_trans hs ?_
      rw [realize_eq_finsetSum_commWordSupport]
      exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) _ hw'
    have h_pair_abs : ∀ a b : Fin k, (CommWord.of a * CommWord.of b).IsFactorOf q →
        ∀ v : Fin k → β, AddIdempSemiring.natLE (v a * v b) (u.realize v) := by
      intro a b hfac v
      by_cases hab : a = b
      · subst hab
        let vT : Fin k → Truncation 2 := fun z ↦ if z = a then one2 else Truncation.zero 2
        have hqa2 : 2 ≤ q.count a := by
          simpa using CommWord.isFactorOf_iff_forall_count_le.mp hfac a
        have hq2 : (q.eval vT).val.1 = 2 := by dsimp [vT]; rw [hv1_eval]; omega
        have hval := congrArg (fun x : Truncation 2 ↦ x.val.1) (hT2q vT)
        rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, Truncation.val_add, hq2]
          at hval
        have hu2 : (u.realize vT).val.1 = 2 := by omega
        rw [realize_eq_finsetSum_commWordSupport, trunc2_val_finsetSum] at hu2
        obtain ⟨w, hw, hw2⟩ := Finset.exists_mem_eq_sup' (commWordSupport_nonempty u)
          (fun w ↦ (w.eval vT).val.1)
        have hw_vT : (w.eval vT).val.1 = 2 := hw2.symm.trans hu2
        dsimp [vT] at hw_vT; rw [hv1_eval a w] at hw_vT
        exact hfac_u hw (pair_isFactorOf_of_counts (Or.inl ⟨rfl, by omega⟩)) v
      · let vT : Fin k → Truncation 2 :=
          fun z ↦ if z = a ∨ z = b then one2 else Truncation.zero 2
        have hv2_eval : ∀ w : CommWord (Fin k),
            (w.eval vT).val.1 = min (w.count a + w.count b) 2 := fun w ↦ by
          rw [trunc2_val_eval_commWord]; congr 1
          have hite : ∀ z : Fin k, (vT z).val.1 =
              (if z = a then 1 else 0) + (if z = b then 1 else 0) := fun z ↦ by
            by_cases hza : z = a <;> by_cases hzb : z = b <;> simp_all [vT, one2]
          simp [hite, mul_add, Finset.sum_add_distrib]
        have hqa1 : 1 ≤ q.count a := by
          have := CommWord.isFactorOf_iff_forall_count_le.mp hfac a
          simp only [CommWord.count_mul, CommWord.count_of, ↓reduceIte] at this; omega
        have hqb1 : 1 ≤ q.count b := by
          have := CommWord.isFactorOf_iff_forall_count_le.mp hfac b
          simp only [CommWord.count_mul, CommWord.count_of, ↓reduceIte] at this; omega
        have hq2 : (q.eval vT).val.1 = 2 := by rw [hv2_eval]; omega
        have hval := congrArg (fun x : Truncation 2 ↦ x.val.1) (hT2q vT)
        rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, Truncation.val_add, hq2]
          at hval
        have hu2 : (u.realize vT).val.1 = 2 := by omega
        rw [realize_eq_finsetSum_commWordSupport, trunc2_val_finsetSum] at hu2
        obtain ⟨w, hw, hw2⟩ := Finset.exists_mem_eq_sup' (commWordSupport_nonempty u)
          (fun w ↦ (w.eval vT).val.1)
        have hw_vT : (w.eval vT).val.1 = 2 := hw2.symm.trans hu2; rw [hv2_eval w] at hw_vT
        have hwab : 2 ≤ w.count a + w.count b := by omega
        have ha_u : AddIdempSemiring.natLE (v a) (u.realize v) :=
          h_var_u a (hq_sub (CommWord.mem_content_iff_count_pos.mpr (by omega))) v
        have hb_u : AddIdempSemiring.natLE (v b) (u.realize v) :=
          h_var_u b (hq_sub (CommWord.mem_content_iff_count_pos.mpr (by omega))) v
        by_cases hwa2 : 2 ≤ w.count a
        · have hxx := hfac_u hw (pair_isFactorOf_of_counts (Or.inl ⟨rfl, hwa2⟩)) v
          have hle_ab : AddIdempSemiring.natLE (v a * v b) (v b + v a * v a) := by
            rw [AddIdempSemiring.natLE_iff, ← h1' (v b) (v a), IsCommMul.mul_comm (v b) (v a),
              AddIdempSemiring.add_self_left]
          exact AddIdempSemiring.natLE_trans hle_ab (AddIdempSemiring.add_natLE_iff.mpr ⟨hb_u, hxx⟩)
        · by_cases hwb2 : 2 ≤ w.count b
          · have hyy := hfac_u hw (pair_isFactorOf_of_counts (Or.inl ⟨rfl, hwb2⟩)) v
            have hle_ab : AddIdempSemiring.natLE (v a * v b) (v a + v b * v b) := by
              rw [AddIdempSemiring.natLE_iff, ← h1' (v a) (v b), AddIdempSemiring.add_self_left]
            exact AddIdempSemiring.natLE_trans hle_ab
              (AddIdempSemiring.add_natLE_iff.mpr ⟨ha_u, hyy⟩)
          · exact hfac_u hw (pair_isFactorOf_of_counts (Or.inr ⟨hab, by omega, by omega⟩)) v
    have h_word_pair : ∀ (n : ℕ) (r : CommWord (Fin k)) (v : Fin k → β),
        r.length = n + 2 →
        ∃ (P : Finset (Fin k × Fin k)), ∃ (hP : P.Nonempty),
          (∀ p ∈ P, (CommWord.of p.1 * CommWord.of p.2).IsFactorOf r) ∧
          r.eval v = AddIdempSemiring.finsetSum P hP (fun p ↦ v p.1 * v p.2) := by
      intro n; induction n with
      | zero =>
        intro r v hr2
        obtain ⟨a, b, rfl⟩ : ∃ a b, r = CommWord.of a * CommWord.of b := by
          obtain ⟨m, hm⟩ := r; change m.card = 2 at hr2
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm
          obtain ⟨s₁, rfl⟩ := Multiset.exists_cons_of_mem ha
          obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp (by simp at hr2; omega : s₁.card = 1)
          subst hb; exact ⟨a, b, CommWord.ext (by simp [Multiset.singleton_add])⟩
        refine ⟨{(a, b)}, Finset.singleton_nonempty _, fun p hp ↦ ?_, by simp⟩
        rw [Finset.mem_singleton] at hp; subst hp; exact CommWord.isFactorOf_refl _
      | succ n ih =>
        intro r v hrn; obtain ⟨m, hm⟩ := r; change m.card = n + 3 at hrn
        obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hm
        obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hc
        have hs0 : s ≠ 0 := Multiset.card_pos.mp (by simp at hrn; omega)
        let r' : CommWord (Fin k) := ⟨s, hs0⟩
        have hr' : r'.length = n + 2 := by change s.card = n + 2; simp at hrn; omega
        have hsplit : (⟨c ::ₘ s, hm⟩ : CommWord (Fin k)) = r' * CommWord.of c :=
          CommWord.ext ((Multiset.singleton_add c s).symm.trans (add_comm _ _))
        obtain ⟨P, hP, hP_fac, hP_sum⟩ := ih r' v hr'
        let Q : Finset (Fin k × Fin k) := P ∪ P.biUnion (fun p ↦ {(p.1, c), (p.2, c)})
        have hQ : Q.Nonempty := hP.mono Finset.subset_union_left
        refine ⟨Q, hQ, fun p hp ↦ ?_, ?_⟩
        · rcases Finset.mem_union.mp hp with hpP | hpU
          · exact (hP_fac p hpP).trans (hsplit ▸ CommWord.isFactorOf_mul_left r' (CommWord.of c))
          · rcases Finset.mem_biUnion.mp hpU with ⟨q', hqP, hqp⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hqp
            rcases hqp with rfl | rfl
            · rw [hsplit]; exact CommWord.isFactorOf_mul_of_isFactorOf
                ((CommWord.isFactorOf_mul_left _ _).trans (hP_fac q' hqP))
                (CommWord.isFactorOf_refl _)
            · rw [hsplit]; exact CommWord.isFactorOf_mul_of_isFactorOf
                ((CommWord.isFactorOf_mul_right _ _).trans (hP_fac q' hqP))
                (CommWord.isFactorOf_refl _)
        · rw [hsplit, CommWord.eval_mul, CommWord.eval_of, hP_sum, AddIdempSemiring.finsetSum_mul,
            congrArg (AddIdempSemiring.finsetSum P hP) (funext fun p ↦ h2' (v p.1) (v p.2) (v c))]
          refine AddIdempSemiring.natLE_antisymm
            ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun p hp ↦ ?_)
            ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun q' hq ↦ ?_)
          · rw [AddIdempSemiring.add_natLE_iff, AddIdempSemiring.add_natLE_iff]
            exact ⟨⟨AddIdempSemiring.natLE_finsetSum hQ (fun p ↦ v p.1 * v p.2)
                (Finset.mem_union_left _ hp),
              AddIdempSemiring.natLE_finsetSum hQ (fun p ↦ v p.1 * v p.2)
                (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp,
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))⟩,
              AddIdempSemiring.natLE_finsetSum hQ (fun p ↦ v p.1 * v p.2)
                (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp,
                  Finset.mem_insert_self _ _⟩))⟩
          · rcases Finset.mem_union.mp hq with hqP | hqU
            · exact AddIdempSemiring.natLE_trans
                (by rw [add_assoc]; exact AddIdempSemiring.natLE_add_left _ _)
                (AddIdempSemiring.natLE_finsetSum hP
                  (fun p ↦ (v p.1 * v p.2 + v p.2 * v c) + v p.1 * v c) hqP)
            · rcases Finset.mem_biUnion.mp hqU with ⟨p, hpP, hqp⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hqp
              rcases hqp with rfl | rfl <;> dsimp only
              · exact AddIdempSemiring.natLE_trans (AddIdempSemiring.natLE_add_right _ _)
                  (AddIdempSemiring.natLE_finsetSum hP (a := p)
                    (fun p ↦ (v p.1 * v p.2 + v p.2 * v c) + v p.1 * v c) hpP)
              · exact AddIdempSemiring.natLE_trans
                  (AddIdempSemiring.natLE_trans
                    (AddIdempSemiring.natLE_add_right (v p.1 * v p.2) (v p.2 * v c))
                    (AddIdempSemiring.natLE_add_left _ _))
                  (AddIdempSemiring.natLE_finsetSum hP (a := p)
                    (fun p ↦ (v p.1 * v p.2 + v p.2 * v c) + v p.1 * v c) hpP)
    intro v
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
      ← AddIdempSemiring.natLE_iff]
    by_cases hq1 : q.length = 1
    · obtain ⟨m, hm⟩ := q; change m.card = 1 at hq1
      obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hq1
      have hqx : (⟨m, hm⟩ : CommWord (Fin k)) = CommWord.of x := CommWord.ext hx
      rw [hqx, CommWord.eval_of]; exact h_var_u x (hq_sub (hqx ▸ by simp)) v
    · have hq2 : 2 ≤ q.length := by have := q.one_le_length; omega
      obtain ⟨P, hP, hP_fac, hP_sum⟩ := h_word_pair (q.length - 2) q v (by omega)
      rw [hP_sum, AddIdempSemiring.finsetSum_natLE_iff]
      exact fun p hp ↦ h_pair_abs p.1 p.2 (hP_fac p hp) v
  rw [satisfiesEquation_iff_forall_commWordSupport_absorb] at hT2 ⊢
  exact ⟨fun q hq ↦ h_abs t₁ q (hT2.1 q hq), fun q hq ↦ h_abs t₂ q (hT2.2 q hq)⟩

private lemma bundled_truncation_two_mem_sigmaA2 :
    AddIdempSemiring.bundled (Truncation 2) ∈
      aiVarietyModels (sigmaA2 : Set addIdempSemiring.FinEquation) := by
  rw [mem_aiVarietyModels_iff, sigmaA2_def]
  intro e he
  change SatisfiesEquation (Truncation 2) e.2.1 e.2.2
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he
  · exact satisfiesEqA_iff_satisfiesEquation_eqA.mp inferInstance
  · rcases Finset.mem_insert.mp he with rfl | he
    · rw [satisfiesEquation_eqA2Basis1_iff]; decide
    · rcases Finset.mem_insert.mp he with rfl | he
      · rw [satisfiesEquation_eqA2Basis2_iff]; decide
      · exact satisfies_commAiAxioms e he

/-- Relative to the commutative ai-semiring axioms, `aiVarietyOf (Truncation 2)` is cut out by
`eqA`, `eqA2Basis1`, and `eqA2Basis2`. -/
theorem aiVarietyOf_truncation_two_eq :
    aiVarietyOf (Truncation 2) = aiVarietyModels (sigmaA2 : Set addIdempSemiring.FinEquation) := by
  refine le_antisymm ?_ ?_
  · rw [AiVariety.le_iff, coe_aiVarietyOf, AddIdempSemiring.variety_def]
    have hcl := isEquationalVariety_iff_closed.mp
      (aiVarietyModels (sigmaA2 : Set addIdempSemiring.FinEquation)).isEquationalVariety
    exact (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr
      (Set.singleton_subset_iff.mpr bundled_truncation_two_mem_sigmaA2)
  · intro B hB
    rw [coe_aiVarietyModels, mem_modelsFinEquations_iff] at hB
    rw [coe_aiVarietyOf, AddIdempSemiring.mem_variety_iff]
    rintro ⟨k, t₁, t₂⟩ hT2
    have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
        (commAiAxioms : Set addIdempSemiring.FinEquation) :=
      mem_modelsFinEquations_iff.mpr fun e he ↦ hB e (Finset.mem_coe.mpr
        (by rw [sigmaA2_def]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_coe.mp he)))))
    exact satisfies_of_sigmaA2 hcomm (hB eqA (by simp [sigmaA2_def]))
      (hB eqA2Basis1 (by simp [sigmaA2_def])) (hB eqA2Basis2 (by simp [sigmaA2_def])) hT2

/-- `sigmaA2` forms a finite equational basis for the equational theory of `Truncation 2`. -/
theorem isBasisFor_sigmaA2_truncation_two :
    IsBasisFor (sigmaA2 : Set addIdempSemiring.FinEquation)
      (finEqTheory addIdempSemiring (Truncation 2)) := by
  rw [isBasisFor_iff]
  refine ⟨fun e he ↦ mem_finEqTheory_iff.mpr
      ((mem_aiVarietyModels_iff.mp bundled_truncation_two_mem_sigmaA2) e he),
    fun e he ↦ derives_fin_iff_forall_modelsFinEquations_zero.{0}.mpr fun B hB ↦ ?_⟩
  have hBT2 : B ∈ aiVarietyOf (Truncation 2) := by
    rw [aiVarietyOf_truncation_two_eq, AiVariety.mem_iff, coe_aiVarietyModels]; exact hB
  exact (mem_aiVarietyOf_iff.mp hBT2) e (mem_finEqTheory_iff.mp he)

end ShortBasisTruncationTwo

/-! ### Multiplicative-Unit Adjunction `UnitExtension` and Finite Embeddings in `varM` -/

section UnitExtensionAndEmbeddings

/-- Multiplicative-identity adjunction `S¹` adjoining a new multiplicative identity and additive
least element `one` to `S`. -/
inductive UnitExtension (S : Type u) : Type u
  /-- Embedded element of `S`. -/
  | some (val : S)
  /-- Adjoined multiplicative identity and additive least element. -/
  | one
  deriving DecidableEq

namespace UnitExtension

/-- Explicit bijection between `UnitExtension S` and `Option S`. -/
def equivOption (S : Type u) : UnitExtension S ≃ Option S where
  toFun | some a => Option.some a | one => Option.none
  invFun | Option.some a => some a | Option.none => one
  left_inv x := by cases x <;> rfl
  right_inv y := by cases y <;> rfl
/-- `equivOption` maps `some a` to `Option.some a`. -/
@[simp, grind =] theorem equivOption_some {S : Type u} (a : S) :
    equivOption S (some a) = Option.some a := rfl
/-- `equivOption` maps `one` to `Option.none`. -/
@[simp, grind =] theorem equivOption_one {S : Type u} : equivOption S one = Option.none := rfl
/-- `UnitExtension S` is always nonempty, witnessed by `one`. -/
instance instNonempty {S : Type u} : Nonempty (UnitExtension S) := ⟨one⟩
/-- `UnitExtension S` is nontrivial whenever `S` is nonempty. -/
instance instNontrivial {S : Type u} [Nonempty S] : Nontrivial (UnitExtension S) :=
  let ⟨a⟩ := ‹Nonempty S›; ⟨some a, one, by simp⟩
/-- `Fintype` instance on `UnitExtension S` when `S` has a `Fintype` instance. -/
instance instFintype {S : Type u} [Fintype S] : Fintype (UnitExtension S) :=
  Fintype.ofEquiv (Option S) (equivOption S).symm
/-- `Finite` instance on `UnitExtension S` when `S` is finite. -/
instance instFinite {S : Type u} [Finite S] : Finite (UnitExtension S) :=
  Finite.of_equiv (Option S) (equivOption S).symm
/-- `Fintype.card (UnitExtension S) = Fintype.card S + 1`. -/
@[simp] theorem card_eq {S : Type u} [Fintype S] :
    Fintype.card (UnitExtension S) = Fintype.card S + 1 :=
  (Fintype.card_congr (equivOption S)).trans Fintype.card_option
/-- `Nat.card (UnitExtension S) = Nat.card S + 1` for finite `S`. -/
@[simp] theorem natCard_eq {S : Type u} [Finite S] :
    Nat.card (UnitExtension S) = Nat.card S + 1 := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_eq]

/-- Addition on `UnitExtension S`, with `one` as additive identity (least element). -/
instance instAdd {S : Type u} [Add S] : Add (UnitExtension S) :=
  ⟨fun | some a, some b => some (a + b) | one, x => x | x, one => x⟩
/-- Multiplication on `UnitExtension S`, with `one` as multiplicative identity. -/
instance instMul {S : Type u} [Mul S] : Mul (UnitExtension S) :=
  ⟨fun | some a, some b => some (a * b) | one, x => x | x, one => x⟩
/-- Addition of embedded elements in `UnitExtension S`. -/
@[simp, grind =] theorem some_add_some {S : Type u} [Add S] (a b : S) :
    (some a : UnitExtension S) + some b = some (a + b) := rfl
/-- Left additive neutrality of `one` in `UnitExtension S`. -/
@[simp, grind =] theorem one_add {S : Type u} [Add S] (x : UnitExtension S) :
    one + x = x := by cases x <;> rfl
/-- Right additive neutrality of `one` in `UnitExtension S`. -/
@[simp, grind =] theorem add_one {S : Type u} [Add S] (x : UnitExtension S) :
    x + one = x := by cases x <;> rfl
/-- Multiplication of embedded elements in `UnitExtension S`. -/
@[simp, grind =] theorem some_mul_some {S : Type u} [Mul S] (a b : S) :
    (some a : UnitExtension S) * some b = some (a * b) := rfl
/-- Left multiplicative neutrality of `one` in `UnitExtension S`. -/
@[simp, grind =] theorem one_mul {S : Type u} [Mul S] (x : UnitExtension S) :
    one * x = x := by cases x <;> rfl
/-- Right multiplicative neutrality of `one` in `UnitExtension S`. -/
@[simp, grind =] theorem mul_one {S : Type u} [Mul S] (x : UnitExtension S) :
    x * one = x := by cases x <;> rfl

private lemma add_mul_left {S : Type u} [AddIdempSemiring S] [SatisfiesEqA S] (x y : S) :
    x + x * y = x * y := by rw [add_comm, SatisfiesEqA.mul_add_left]
private lemma add_mul_right {S : Type u} [AddIdempSemiring S] [IsCommMul S] [SatisfiesEqA S]
    (x y : S) : y + x * y = x * y := by rw [add_comm, SatisfiesEqA.mul_add_right]

/-- When `S` is a commutative ai-semiring satisfying `SatisfiesEqA`, `UnitExtension S` is an
additively idempotent semiring. -/
instance instAddIdempSemiring {S : Type u} [AddIdempSemiring S] [IsCommMul S] [SatisfiesEqA S] :
    AddIdempSemiring (UnitExtension S) where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [add_assoc]
  add_comm a b := by cases a <;> cases b <;> simp [add_comm]
  add_self a := by cases a <;> simp
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [mul_assoc]
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;> simp [left_distrib, SatisfiesEqA.mul_add_left, add_mul_left]
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;>
      simp [right_distrib, SatisfiesEqA.mul_add_right, add_mul_right]
/-- `CommSemigroup` instance on `UnitExtension S`. -/
instance instCommSemigroup {S : Type u} [AddIdempSemiring S] [IsCommMul S] [SatisfiesEqA S] :
    CommSemigroup (UnitExtension S) where
  toSemigroup := instAddIdempSemiring.toSemigroup
  mul_comm a b := by cases a <;> cases b <;> simp [IsCommMul.mul_comm]
/-- `UnitExtension S` preserves `SatisfiesEqA`. -/
instance instSatisfiesEqA {S : Type u} [AddIdempSemiring S] [IsCommMul S] [SatisfiesEqA S] :
    SatisfiesEqA (UnitExtension S) where
  mul_add_left a b := by cases a <;> cases b <;> simp [SatisfiesEqA.mul_add_left]
/-- `one` is the least element under `natLE` in `UnitExtension S`. -/
theorem natLE_one_left {S : Type u} [AddIdempSemiring S] [IsCommMul S] [SatisfiesEqA S]
    (x : UnitExtension S) : AddIdempSemiring.natLE one x := one_add x
/-- Canonical `addIdempSemiring`-embedding `a ↦ some a` of `S` into `UnitExtension S`. -/
def ofEmbedding (S : Type u) [AddIdempSemiring S] [IsCommMul S] [SatisfiesEqA S] :
    S ↪[addIdempSemiring] UnitExtension S where
  toFun := some
  inj' _ _ h := UnitExtension.some.inj h
  map_fun' f _ := by cases f <;> rfl
  map_rel' r := r.elim
/-- Underlying map of `UnitExtension.ofEmbedding S` sends `a` to `some a`. -/
@[simp, grind =] theorem ofEmbedding_apply {S : Type u} [AddIdempSemiring S] [IsCommMul S]
    [SatisfiesEqA S] (a : S) : ofEmbedding S a = some a := rfl
private def unoneVal {S : Type u} {z : UnitExtension S} (hz : z ≠ one) : S :=
  match z, hz with | some a, _ => a | one, h => (h rfl).elim
@[simp] private lemma some_unoneVal {S : Type u} {z : UnitExtension S} (hz : z ≠ one) :
    some (unoneVal hz) = z := by cases z with | some _ => rfl | one => exact (hz rfl).elim

end UnitExtension

/-- Every `AddIdempSemiring S` in `varM` has commutative multiplication (`IsCommMul S`). -/
theorem isCommMul_of_bundled_mem_varM {S : Type} [AddIdempSemiring S]
    (hS : AddIdempSemiring.bundled S ∈ varM) : IsCommMul S := by
  have hSA : AddIdempSemiring.bundled S ∈ varA := varM_le_varA hS
  rw [AiVariety.mem_iff, varA_def, coe_aiVarietyModels, mem_modelsFinEquations_iff] at hSA
  have hmc : SatisfiesEquation S mulCommEq.2.1 mulCommEq.2.2 :=
    hSA mulCommEq (by simp [sigmaA_def, commAiAxioms_def])
  rw [mulCommEq_def] at hmc; exact ⟨fun a b ↦ hmc ![a, b]⟩

/-- Every `AddIdempSemiring S` in `varM` satisfies `SatisfiesEqA S`. -/
theorem satisfiesEqA_of_bundled_mem_varM {S : Type} [AddIdempSemiring S]
    (hS : AddIdempSemiring.bundled S ∈ varM) : SatisfiesEqA S := by
  have hSA : AddIdempSemiring.bundled S ∈ varA := varM_le_varA hS
  rw [AiVariety.mem_iff, varA_def, coe_aiVarietyModels, mem_modelsFinEquations_iff] at hSA
  exact satisfiesEqA_iff_satisfiesEquation_eqA.mpr (hSA eqA (by simp [sigmaA_def]))

/-- If `S` belongs to `varM`, then its unit extension `UnitExtension S` also belongs to `varM`. -/
theorem bundled_unitExtension_mem_varM {S : Type} [AddIdempSemiring S] [IsCommMul S]
    [SatisfiesEqA S] (hS : AddIdempSemiring.bundled S ∈ varM) :
    AddIdempSemiring.bundled (UnitExtension S) ∈ varM := by
  classical
  rw [varM_def, mem_aiVarietyOf_iff] at hS ⊢
  rintro ⟨n, t₁, t₂⟩ hN
  change SatisfiesEquation (UnitExtension S) t₁ t₂
  rw [satisfiesEquation_iff_forall_commWordSupport_absorb] at hN ⊢
  have habs : ∀ (u : addIdempSemiring.Term (Fin n)) (q : CommWord (Fin n)),
      SatisfiesEquation MaxPlusNat u (AddIdempSemiring.addTerm u q.toTerm) →
      SatisfiesEquation (UnitExtension S) u (AddIdempSemiring.addTerm u q.toTerm) := by
    intro u q hNu v
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
      ← AddIdempSemiring.natLE_iff]
    by_cases hq1 : q.eval v = .one
    · rw [hq1]; exact UnitExtension.natLE_one_left _
    · have hq_sub : q.content ⊆ u.varFinset := content_subset_of_satisfies_maxPlusNat hNu
      let Y : Finset (Fin n) := Finset.univ.filter fun j ↦ v j ≠ .one
      let instMonU : CommMonoid (UnitExtension S) :=
        { toSemigroup := inferInstance, mul_comm := IsCommMul.mul_comm, one := .one,
          one_mul := UnitExtension.one_mul, mul_one := UnitExtension.mul_one }
      have hqY : (q.content ∩ Y).Nonempty := by
        by_contra hnot
        rw [Finset.not_nonempty_iff_eq_empty] at hnot; apply hq1
        let _ : CommMonoid (UnitExtension S) := instMonU
        rw [commWord_eval_eq_monoid_prod]
        refine Multiset.prod_eq_one fun y hy ↦ ?_
        rcases Multiset.mem_map.mp hy with ⟨z, hzw, rfl⟩
        by_contra hzne
        have hz_inter : z ∈ q.content ∩ Y :=
          Finset.mem_inter.mpr ⟨CommWord.mem_content.mpr hzw,
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzne⟩⟩
        rw [hnot] at hz_inter; exact Finset.notMem_empty z hz_inter
      obtain ⟨j₀, hj₀⟩ := id hqY
      have hv₀ : v j₀ ≠ .one := (Finset.mem_filter.mp (Finset.mem_inter.mp hj₀).2).2
      let a₀ : S := UnitExtension.unoneVal hv₀
      let vS : Fin n → S := fun j ↦ if hj : v j ≠ .one then UnitExtension.unoneVal hj else a₀
      let r : CommWord (Fin n) := restrictWord Y q hqY
      let WY := (commWordSupport u).filter fun w ↦ (w.content ∩ Y).Nonempty
      have hWY_iff : ∀ w, w ∈ WY ↔ w ∈ commWordSupport u ∧ (w.content ∩ Y).Nonempty :=
        fun _ ↦ Finset.mem_filter
      have hWY_mem : ∀ w ∈ WY, (w.content ∩ Y).Nonempty := fun w hw ↦ (hWY_iff w).mp hw |>.2
      have hWY_ne : WY.Nonempty := by
        obtain ⟨w₀, hw₀, hjw₀⟩ := Finset.mem_biUnion.mp
          ((varFinset_eq_biUnion_content u) ▸ hq_sub (Finset.mem_inter.mp hj₀).1)
        exact ⟨w₀, (hWY_iff w₀).mpr ⟨hw₀,
          ⟨j₀, Finset.mem_inter.mpr ⟨hjw₀, (Finset.mem_inter.mp hj₀).2⟩⟩⟩⟩
      let vTerm := commWordFinsetToTerm (restrictFinset Y WY hWY_mem)
        (hWY_ne.attach.image _)
      have hN_vr : SatisfiesEquation MaxPlusNat vTerm
          (AddIdempSemiring.addTerm vTerm r.toTerm) := by
        intro vN
        let vN' : Fin n → MaxPlusNat := fun j ↦ if j ∈ Y then vN j else ⟨0⟩
        have hrestN := restrictWord_eval_and_realize_eq ⟨0⟩
          (fun _ ↦ MaxPlusNat.ext (by simp)) (fun _ ↦ MaxPlusNat.natLE_iff.mpr (Nat.zero_le _))
          Y vN vN' (fun j hj ↦ by simp [vN', hj]) (fun j hj ↦ by simp [vN', hj])
        have h := hNu vN'
        rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm,
          hrestN.2 u WY hWY_ne hWY_mem hWY_iff, ← hrestN.1 q hqY] at h
        rwa [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm]
      have hS_vr : SatisfiesEquation S vTerm (AddIdempSemiring.addTerm vTerm r.toTerm) :=
        hS ⟨n, vTerm, AddIdempSemiring.addTerm vTerm r.toTerm⟩ hN_vr
      have hU_rest := restrictWord_eval_and_realize_eq UnitExtension.one UnitExtension.one_mul
        UnitExtension.natLE_one_left Y (fun j ↦ UnitExtension.some (vS j)) v
        (fun j hj ↦ by have hj' : v j ≠ .one := (Finset.mem_filter.mp hj).2; simp [vS, hj'])
        (fun j hj ↦ by
          simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; exact hj)
      have hsome_term : ∀ t : addIdempSemiring.Term (Fin n),
          t.realize (fun j ↦ UnitExtension.some (vS j)) = UnitExtension.some (t.realize vS) :=
        fun _ ↦ HomClass.realize_term (UnitExtension.ofEmbedding S).toHom
      have hq_val : q.eval v = UnitExtension.some (r.eval vS) := by
        rw [← hU_rest.1 q hqY, ← CommWord.realize_toTerm, hsome_term, CommWord.realize_toTerm]
      have hu_val : u.realize v = UnitExtension.some (vTerm.realize vS) := by
        rw [hU_rest.2 u WY hWY_ne hWY_mem hWY_iff, hsome_term]
      have hSv := hS_vr vS; rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm] at hSv
      rw [hq_val, hu_val, AddIdempSemiring.natLE_iff, UnitExtension.some_add_some, add_comm, ← hSv]
  exact ⟨fun w hw ↦ habs t₁ w (hN.1 w hw), fun w hw ↦ habs t₂ w (hN.2 w hw)⟩

/-- Every finite `AddIdempSemiring S` in `varM` embeds into a finite, finitely based member `T` of
`varM` whose generated variety `aiVarietyOf T` is also finitely based. -/
theorem exists_finite_finitelyBased_embedding_of_mem_varM {S : Type} [AddIdempSemiring S]
    [Finite S] (hS : AddIdempSemiring.bundled S ∈ varM) :
    ∃ (T : Type) (_ : AddIdempSemiring T) (_ : Finite T),
      AddIdempSemiring.bundled T ∈ varM ∧ IsFinitelyBased addIdempSemiring T ∧
      IsFinitelyBasedClass (aiVarietyOf T : AiClass) ∧ Nonempty (S ↪[addIdempSemiring] T) := by
  let _ : IsCommMul S := isCommMul_of_bundled_mem_varM hS
  let _ : SatisfiesEqA S := satisfiesEqA_of_bundled_mem_varM hS
  have hAT : SatisfiesEquation (UnitExtension S) eqA.2.1 eqA.2.2 :=
    satisfiesEqA_iff_satisfiesEquation_eqA.mp inferInstance
  have honeT : ∃ e : UnitExtension S, ∀ x : UnitExtension S, e * x = x :=
    ⟨UnitExtension.one, UnitExtension.one_mul⟩
  exact ⟨UnitExtension S, inferInstance, inferInstance, bundled_unitExtension_mem_varM hS,
    isFinitelyBased_of_finite_mulIdentity hAT honeT,
    isFinitelyBasedClass_aiVarietyOf_finite_mulIdentity hAT honeT, ⟨UnitExtension.ofEmbedding S⟩⟩

/-- Bundled formulation: every finite bundled structure `B ∈ varM` embeds into a finite, finitely
based `AddIdempSemiring T` in `varM`. -/
theorem exists_finite_finitelyBased_bundled_embedding_of_mem_varM
    (B : Bundled.{0} addIdempSemiring.Structure) (hB : B ∈ varM) [Finite B] :
    ∃ (T : Type) (_ : AddIdempSemiring T) (_ : Finite T),
      AddIdempSemiring.bundled T ∈ varM ∧ IsFinitelyBased addIdempSemiring T ∧
      IsFinitelyBasedClass (aiVarietyOf T : AiClass) ∧ Nonempty (B ↪[addIdempSemiring] T) := by
  have hBA : B ∈ varA := varM_le_varA hB
  have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
      (commAiAxioms : Set addIdempSemiring.FinEquation) := by
    rw [AiVariety.mem_iff, varA_def, coe_aiVarietyModels, sigmaA_def, mem_modelsFinEquations_iff]
      at hBA
    exact mem_modelsFinEquations_iff.mpr fun e he ↦ hBA e (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp he))))
  rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, _, hstr, _⟩
  rcases B with ⟨S, str⟩; dsimp only at inst1 hstr hB ⊢; subst hstr
  let _ : AddIdempSemiring S := inst1
  exact exists_finite_finitelyBased_embedding_of_mem_varM (S := S) hB

end UnitExtensionAndEmbeddings

end Papers.arxiv_2609_25843
