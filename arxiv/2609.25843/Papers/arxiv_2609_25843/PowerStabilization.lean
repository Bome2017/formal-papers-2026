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

public import Papers.arxiv_2609_25843.Truncations
public import Papers.arxiv_2609_25843.NonfiniteInterval
public import Mathlib.Order.Atoms

import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.WithOne.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Power-Stabilization Subvarieties and Absence of Maximal Proper Subvarieties

This module studies the power-stabilization subvarieties `varP k = varM ⊓ [x^k ≈ x^(k + 1)]`
(`k ≥ 1`) of the max-plus variety `varM`, proves the word-combination absorption law under `sigmaP2`
both semantically and syntactically, establishes finite equational bases for `varP 2` (`sigmaP2`)
and `varP 1` (`sigmaP1`), classifies finite basedness of `varP k` (`k ≤ 2`), proves strict
monotonicity `varP 1 < varP 2 < varP 3 < ⋯` with join `⨆_{k ≥ 1} varP k = varM`, and deduces that
`varM` has no maximal proper subvariety (no subvariety covers `varM` and `SubvarietyLattice varM`
has no coatoms), all proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.sigmaP2`, `Papers.arxiv_2609_25843.combineWordMultiset`,
  `Papers.arxiv_2609_25843.combineCommWord`,
  `Papers.arxiv_2609_25843.satisfies_combineCommWord_absorb`,
  `Papers.arxiv_2609_25843.derives_sigmaP2_combineCommWord_absorb`:
  word-combination construction and absorption law over `sigmaP2`.
- `Papers.arxiv_2609_25843.varP_two_eq_aiVarietyModels`,
  `Papers.arxiv_2609_25843.isFinitelyBasedClass_varP_two`:
  finite equational basis `sigmaP2` for `varP 2`.
- `Papers.arxiv_2609_25843.sigmaP1`,
  `Papers.arxiv_2609_25843.varP_one_eq_aiVarietyModels`,
  `Papers.arxiv_2609_25843.varD_le_varP_of_three_le`,
  `Papers.arxiv_2609_25843.isFinitelyBasedClass_varP_iff`,
  `Papers.arxiv_2609_25843.varP_lt_varP_succ`,
  `Papers.arxiv_2609_25843.strictMonoOn_varP`,
  `Papers.arxiv_2609_25843.iSup_varP_eq_varM`:
  complete finite-basis classification and strictly increasing join chain of `varP k`.
- `Papers.arxiv_2609_25843.exists_strictly_between_varM`,
  `Papers.arxiv_2609_25843.not_covBy_varM`,
  `Papers.arxiv_2609_25843.not_isCoatom_subvarietyLattice_varM`:
  absence of maximal proper subvarieties of `varM`.

## Source correspondence

- Source file: `SY.tex`, Section 10 (,
  lines 888–977):
  - Lemma 10.1 (, lines 895–927): `sigmaP2`, `combineWordMultiset`,
    `combineCommWord`, `satisfies_combineCommWord_absorb`,
    `derives_sigmaP2_combineCommWord_absorb`.
  - Theorem 10.2 (, lines 929–954): `varP_two_eq_aiVarietyModels`,
    `isFinitelyBasedClass_varP_two`.
  - Theorem 10.3 (, lines 956–971): `sigmaP1`,
    `varP_one_eq_aiVarietyModels`, `varD_le_varP_of_three_le`, `isFinitelyBasedClass_varP_iff`,
    `varP_lt_varP_succ`, `strictMonoOn_varP`, `iSup_varP_eq_varM`.
  - Corollary 10.4 (, lines 972–977): `exists_strictly_between_varM`,
    `not_covBy_varM`, `not_isCoatom_subvarietyLattice_varM`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Word Combination and Absorption under `sigmaP2` -/

section WordCombination

/-- Finite equational basis `sigmaP2` consisting of the commutative ai-semiring axioms, `eqA`,
`eqB`, and `powerStabEq 2` (`x^2 ≈ x^3`). -/
def sigmaP2 : Finset addIdempSemiring.FinEquation :=
  insert (powerStabEq 2) sigmaA

/-- Definitional equality for `sigmaP2`. -/
theorem sigmaP2_def : sigmaP2 = insert (powerStabEq 2) sigmaA := rfl

/-- Underlying multiset of the combined word of `r` and `s`: a variable occurs twice if it occurs
at least twice in `r` or `s`, and otherwise occurs once precisely when it occurs in both `r` and
`s`. -/
def combineWordMultiset {α : Type*} [DecidableEq α] (r s : CommWord α) : Multiset α :=
  ∑ x ∈ r.content ∪ s.content,
    Multiset.replicate
      (if 2 ≤ r.count x ∨ 2 ≤ s.count x then 2
       else if x ∈ r.content ∧ x ∈ s.content then 1
       else 0) x

/-- Definitional equality for `combineWordMultiset`. -/
theorem combineWordMultiset_def {α : Type*} [DecidableEq α] (r s : CommWord α) :
    combineWordMultiset r s =
      ∑ x ∈ r.content ∪ s.content,
        Multiset.replicate
          (if 2 ≤ r.count x ∨ 2 ≤ s.count x then 2
           else if x ∈ r.content ∧ x ∈ s.content then 1
           else 0) x := rfl

/-- Letter multiplicity in `combineWordMultiset r s`. -/
@[simp, grind =] theorem count_combineWordMultiset {α : Type*} [DecidableEq α]
    (r s : CommWord α) (x : α) :
    (combineWordMultiset r s).count x =
      if 2 ≤ r.count x ∨ 2 ≤ s.count x then 2
      else if x ∈ r.content ∧ x ∈ s.content then 1
      else 0 := by
  rw [combineWordMultiset_def, Multiset.count_sum']
  simp only [Multiset.count_replicate, Finset.sum_ite_eq']
  by_cases hx : x ∈ r.content ∪ s.content
  · simp [hx]
  · have hxr : x ∉ r.content := fun h ↦ hx (Finset.mem_union_left _ h)
    have hxs : x ∉ s.content := fun h ↦ hx (Finset.mem_union_right _ h)
    have hr0 : r.count x = 0 := by
      by_contra hc; exact hxr (CommWord.mem_content_iff_count_pos.mpr (Nat.pos_of_ne_zero hc))
    have hs0 : s.count x = 0 := by
      by_contra hc; exact hxs (CommWord.mem_content_iff_count_pos.mpr (Nat.pos_of_ne_zero hc))
    simp [hx, hxr, hxs, hr0, hs0]

/-- Combined commutative word associated with `r` and `s` when `combineWordMultiset r s` is
nonempty. -/
def combineCommWord {α : Type*} [DecidableEq α] (r s : CommWord α)
    (hne : combineWordMultiset r s ≠ 0) : CommWord α :=
  ⟨combineWordMultiset r s, hne⟩

/-- Definitional equality for `combineCommWord`. -/
theorem combineCommWord_def {α : Type*} [DecidableEq α] (r s : CommWord α)
    (hne : combineWordMultiset r s ≠ 0) :
    combineCommWord r s hne = ⟨combineWordMultiset r s, hne⟩ := rfl

/-- Underlying multiset of `combineCommWord r s hne`. -/
@[simp, grind =] theorem multiset_combineCommWord {α : Type*} [DecidableEq α]
    (r s : CommWord α) (hne : combineWordMultiset r s ≠ 0) :
    (combineCommWord r s hne).multiset = combineWordMultiset r s := rfl

/-- Letter multiplicity in `combineCommWord r s hne`. -/
@[simp, grind =] theorem count_combineCommWord {α : Type*} [DecidableEq α]
    (r s : CommWord α) (hne : combineWordMultiset r s ≠ 0) (x : α) :
    (combineCommWord r s hne).count x =
      if 2 ≤ r.count x ∨ 2 ≤ s.count x then 2
      else if x ∈ r.content ∧ x ∈ s.content then 1
      else 0 :=
  count_combineWordMultiset r s x

private lemma eq_of_structure_fields_univ {M : Type*} {s₁ s₂ : addIdempSemiring.Structure M}
    (hf : ∀ {n} (f : addIdempSemiring.Functions n) (x : Fin n → M),
      @Structure.funMap _ _ s₁ n f x = @Structure.funMap _ _ s₂ n f x) : s₁ = s₂ := by
  rcases s₁ with ⟨_, _⟩; rcases s₂ with ⟨_, _⟩
  congr <;> [funext _ f x; funext _ r] <;> [exact hf f x; exact r.elim]

private lemma exists_instances_of_satisfies_commAiAxioms {S : Type*}
    [str : addIdempSemiring.Structure S]
    (h : ∀ e ∈ commAiAxioms, SatisfiesEquation S e.2.1 e.2.2) :
    ∃ (inst1 : AddIdempSemiring S) (inst2 : CommSemigroup S),
      @AddIdempSemiring.toStructure S inst1 = str ∧
        inst1.toSemigroup = inst2.toSemigroup := by
  let inst1 := AddIdempSemiring.addIdempSemiringOfModels S
    (fun e he ↦ h e (by rw [commAiAxioms_def]; exact Finset.mem_insert_of_mem he))
  let inst2 := commSemigroupOfModels S h
  refine ⟨inst1, inst2, ?_, rfl⟩
  apply eq_of_structure_fields_univ
  intro n f x
  cases f <;>
    exact congrArg (str.funMap _) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma multiset_prod_map_eq_finset_prod {α M : Type*} [DecidableEq α] [CommMonoid M]
    (F : Finset α) (m : Multiset α) (hm : ∀ x ∈ m, x ∈ F) (f : α → M) :
    (m.map f).prod = ∏ a ∈ F, f a ^ m.count a := by
  induction m using Multiset.induction with
  | empty => simp
  | @cons x s ih =>
    have hxF : x ∈ F := hm x (Multiset.mem_cons_self x s)
    have hsF : ∀ y ∈ s, y ∈ F := fun y hy ↦ hm y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.map_cons, Multiset.prod_cons, ih hsF,
      ← Finset.mul_prod_erase F _ hxF, ← mul_assoc, ← pow_succ', mul_comm (f x ^ _)]
    have h1 : (x ::ₘ s).count x = s.count x + 1 := Multiset.count_cons_self x s
    rw [← Finset.mul_prod_erase F (fun a ↦ f a ^ (x ::ₘ s).count a) hxF, h1, mul_comm (f x ^ _)]
    refine congrArg (· * f x ^ (s.count x + 1)) (Finset.prod_congr rfl fun a ha ↦ ?_)
    rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase ha)]

private lemma powPos_eq_of_stab_two {S : Type*} [Semigroup S]
    (hstab : ∀ x : S, powPos x 2 = powPos x 3) (x : S) (m : ℕ) :
    powPos x m = powPos x (min m 2) := by
  by_cases hm2 : m ≤ 2
  · rw [Nat.min_eq_left hm2]
  · rw [Nat.min_eq_right (by omega)]
    have hge : ∀ d : ℕ, powPos x (2 + d) = powPos x 2 := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show 2 + (d + 1) = (2 + d) + 1 by omega, powPos_succ x (by omega), ih,
          ← powPos_succ x (by decide : 1 ≤ 2), ← hstab x]
    rw [show m = 2 + (m - 2) from (Nat.add_sub_of_le (by omega)).symm, hge]

private lemma coe_pow_withOne_eq_powPos_gen {S : Type*} [CommSemigroup S] (x : S) {m : ℕ}
    (hm : 1 ≤ m) :
    (x : WithOne S) ^ m = ((powPos x m : S) : WithOne S) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm) with ⟨d, rfl⟩
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Nat.succ_eq_add_one] at ih ⊢
    rw [pow_succ, powPos_succ x (Nat.succ_pos d), WithOne.coe_mul, ih (Nat.succ_pos d)]

private lemma eval_eq_of_min_count_two_eq {α S : Type*} [DecidableEq α] [Semigroup S]
    [IsCommMul S] (hstab : ∀ x : S, powPos x 2 = powPos x 3)
    {w₁ w₂ : CommWord α} (hcnt : ∀ a : α, min (w₁.count a) 2 = min (w₂.count a) 2)
    (v : α → S) : w₁.eval v = w₂.eval v := by
  let _ : CommSemigroup S := CommWord.commSemigroupOfIsCommMul
  let F : Finset α := w₁.content ∪ w₂.content
  have hm₁ : ∀ x ∈ w₁.multiset, x ∈ F := fun x hx ↦
    Finset.mem_union_left _ (CommWord.mem_content.mpr hx)
  have hm₂ : ∀ x ∈ w₂.multiset, x ∈ F := fun x hx ↦
    Finset.mem_union_right _ (CommWord.mem_content.mpr hx)
  apply WithOne.coe_injective
  rw [CommWord.eval_def, CommWord.eval_def, WithOne.coe_unone, WithOne.coe_unone,
    multiset_prod_map_eq_finset_prod F w₁.multiset hm₁,
    multiset_prod_map_eq_finset_prod F w₂.multiset hm₂]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  change (v a : WithOne S) ^ w₁.count a = (v a : WithOne S) ^ w₂.count a
  have ha := hcnt a
  rcases Nat.eq_zero_or_pos (w₁.count a) with h0 | hpos1
  · have h0' : w₂.count a = 0 := by omega
    simp [h0, h0']
  · have hpos2 : 1 ≤ w₂.count a := by omega
    rw [coe_pow_withOne_eq_powPos_gen (v a) hpos1, coe_pow_withOne_eq_powPos_gen (v a) hpos2,
      powPos_eq_of_stab_two hstab (v a) (w₁.count a),
      powPos_eq_of_stab_two hstab (v a) (w₂.count a), ha]

private def msOfCounts {α : Type*} (F : Finset α) (c : α → ℕ) : Multiset α :=
  ∑ x ∈ F, Multiset.replicate (c x) x

private lemma count_msOfCounts {α : Type*} [DecidableEq α] (F : Finset α) (c : α → ℕ) (x : α) :
    (msOfCounts F c).count x = if x ∈ F then c x else 0 := by
  simp [msOfCounts, Multiset.count_sum', Multiset.count_replicate]

private lemma factor_eval_natLE {α S : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hA : ∀ x y : S, x * y + x = x * y) {q w : CommWord α} (hqw : q.IsFactorOf w) (v : α → S) :
    AddIdempSemiring.natLE (q.eval v) (w.eval v) := by
  rcases CommWord.isFactorOf_iff_eq_or_exists_mul.mp hqw with rfl | ⟨p, rfl⟩
  · exact AddIdempSemiring.natLE_refl _
  · rw [CommWord.eval_mul, AddIdempSemiring.natLE_iff, add_comm, hA]

private lemma combineCommWord_eval_natLE {α S : Type*} [DecidableEq α] [AddIdempSemiring S]
    [IsCommMul S] (hA : ∀ x y : S, x * y + x = x * y)
    (hB : ∀ x y : S, x * x + y * y + x * y = x * x + y * y)
    (hstab : ∀ x : S, powPos x 2 = powPos x 3)
    {r s : CommWord α} (hr : ∀ x, r.count x ≤ 2) (hs : ∀ x, s.count x ≤ 2)
    (hne : combineWordMultiset r s ≠ 0) (v : α → S) :
    AddIdempSemiring.natLE ((combineCommWord r s hne).eval v) (r.eval v + s.eval v) := by
  let w := combineCommWord r s hne
  let F : Finset α := r.content ∪ s.content
  let cAB : α → ℕ := fun x ↦
    if r.count x = 2 ∧ s.count x = 0 then 2
    else if r.count x = 2 ∧ s.count x = 1 then 1 else 0
  let cDC : α → ℕ := fun x ↦
    if r.count x = 0 ∧ s.count x = 2 then 2
    else if r.count x = 1 ∧ s.count x = 2 then 1 else 0
  let cOut : α → ℕ := fun x ↦
    if (r.count x = 1 ∧ s.count x = 1) ∨ (r.count x = 2 ∧ s.count x = 1) ∨
        (r.count x = 1 ∧ s.count x = 2) then 1
    else if r.count x = 2 ∧ s.count x = 2 then 2 else 0
  let mAB := msOfCounts F cAB
  let mDC := msOfCounts F cDC
  let mOut := msOfCounts F cOut
  have hmemF_iff : ∀ x : α, x ∈ F ↔ 1 ≤ r.count x ∨ 1 ≤ s.count x := fun x ↦ by
    simp only [F, Finset.mem_union, CommWord.mem_content_iff_count_pos]
    omega
  have hw_cnt : ∀ x : α, w.count x =
      mOut.count x + mAB.count x + mDC.count x := fun x ↦ by
    have hrx := hr x; have hsx := hs x
    have hmr : x ∈ r.content ↔ 1 ≤ r.count x := by
      rw [CommWord.mem_content_iff_count_pos]; omega
    have hms : x ∈ s.content ↔ 1 ≤ s.count x := by
      rw [CommWord.mem_content_iff_count_pos]; omega
    simp only [w, mOut, mAB, mDC, count_combineCommWord, count_msOfCounts, hmr, hms, hmemF_iff x,
      cOut, cAB, cDC]
    split_ifs <;> omega
  have hr_le : ∀ x : α, mOut.count x + mAB.count x ≤ r.count x := fun x ↦ by
    have hrx := hr x; have hsx := hs x
    simp only [mOut, mAB, count_msOfCounts, hmemF_iff x, cOut, cAB]
    split_ifs <;> omega
  have hs_le : ∀ x : α, mOut.count x + mDC.count x ≤ s.count x := fun x ↦ by
    have hrx := hr x; have hsx := hs x
    simp only [mOut, mDC, count_msOfCounts, hmemF_iff x, cOut, cDC]
    split_ifs <;> omega
  by_cases hAB0 : mAB = 0
  · have hfac : w.IsFactorOf s := by
      rw [CommWord.isFactorOf_iff_forall_count_le]
      intro x
      have h0 : mAB.count x = 0 := by simp [hAB0]
      have h1 := hw_cnt x; have h2 := hs_le x
      omega
    exact AddIdempSemiring.natLE_trans (factor_eval_natLE hA hfac v)
      (AddIdempSemiring.natLE_add_right _ _)
  · by_cases hDC0 : mDC = 0
    · have hfac : w.IsFactorOf r := by
        rw [CommWord.isFactorOf_iff_forall_count_le]
        intro x
        have h0 : mDC.count x = 0 := by simp [hDC0]
        have h1 := hw_cnt x; have h2 := hr_le x
        omega
      exact AddIdempSemiring.natLE_trans (factor_eval_natLE hA hfac v)
        (AddIdempSemiring.natLE_add_left _ _)
    · let p : CommWord α := ⟨mAB, hAB0⟩
      let q : CommWord α := ⟨mDC, hDC0⟩
      have hp_cnt : ∀ y : α, p.count y = mAB.count y := fun _ ↦ rfl
      have hq_cnt : ∀ y : α, q.count y = mDC.count y := fun _ ↦ rfl
      by_cases hOut0 : mOut = 0
      · have hp_fac : p.IsFactorOf r := by
          rw [CommWord.isFactorOf_iff_forall_count_le]
          intro x
          have h0 : mOut.count x = 0 := by simp [hOut0]
          have h1 := hr_le x
          rw [hp_cnt]; omega
        have hq_fac : q.IsFactorOf s := by
          rw [CommWord.isFactorOf_iff_forall_count_le]
          intro x
          have h0 : mOut.count x = 0 := by simp [hOut0]
          have h1 := hs_le x
          rw [hq_cnt]; omega
        have hp_sq : p.eval v = (p * p).eval v :=
          eval_eq_of_min_count_two_eq hstab (fun x ↦ by
            have h0 : mOut.count x = 0 := by simp [hOut0]
            have hrx := hr x; have hsx := hs x
            simp only [mOut, count_msOfCounts, hmemF_iff x, cOut] at h0
            rw [CommWord.count_mul, hp_cnt]
            simp only [mAB, count_msOfCounts, hmemF_iff x, cAB]
            split_ifs at h0 ⊢ <;> omega) v
        have hq_sq : q.eval v = (q * q).eval v :=
          eval_eq_of_min_count_two_eq hstab (fun x ↦ by
            have h0 : mOut.count x = 0 := by simp [hOut0]
            have hrx := hr x; have hsx := hs x
            simp only [mOut, count_msOfCounts, hmemF_iff x, cOut] at h0
            rw [CommWord.count_mul, hq_cnt]
            simp only [mDC, count_msOfCounts, hmemF_iff x, cDC]
            split_ifs at h0 ⊢ <;> omega) v
        have hw_pq : w = p * q := CommWord.ext_count fun x ↦ by
          have h0 : mOut.count x = 0 := by simp [hOut0]
          have h1 := hw_cnt x
          rw [CommWord.count_mul, hp_cnt, hq_cnt]; omega
        have hB_pq : AddIdempSemiring.natLE (w.eval v) (p.eval v + q.eval v) := by
          rw [AddIdempSemiring.natLE_iff, add_comm, hp_sq, hq_sq, hw_pq,
            CommWord.eval_mul, CommWord.eval_mul, CommWord.eval_mul, hB]
        exact AddIdempSemiring.natLE_trans hB_pq
          (AddIdempSemiring.add_natLE_add (factor_eval_natLE hA hp_fac v)
            (factor_eval_natLE hA hq_fac v))
      · let g : CommWord α := ⟨mOut, hOut0⟩
        have hg_cnt : ∀ y : α, g.count y = mOut.count y := fun _ ↦ rfl
        let r₀ : CommWord α := g * p
        let s₀ : CommWord α := g * q
        have hr₀_fac : r₀.IsFactorOf r := by
          rw [CommWord.isFactorOf_iff_forall_count_le]
          intro x
          dsimp only [r₀]
          rw [CommWord.count_mul, hg_cnt, hp_cnt]
          exact hr_le x
        have hs₀_fac : s₀.IsFactorOf s := by
          rw [CommWord.isFactorOf_iff_forall_count_le]
          intro x
          dsimp only [s₀]
          rw [CommWord.count_mul, hg_cnt, hq_cnt]
          exact hs_le x
        have hr₀_sq : r₀.eval v = (g * (p * p)).eval v :=
          eval_eq_of_min_count_two_eq hstab (fun x ↦ by
            have hrx := hr x; have hsx := hs x
            dsimp only [r₀]
            rw [CommWord.count_mul, CommWord.count_mul, CommWord.count_mul, hg_cnt, hp_cnt]
            simp only [mOut, mAB, count_msOfCounts, hmemF_iff x, cOut, cAB]
            split_ifs <;> omega) v
        have hs₀_sq : s₀.eval v = (g * (q * q)).eval v :=
          eval_eq_of_min_count_two_eq hstab (fun x ↦ by
            have hrx := hr x; have hsx := hs x
            dsimp only [s₀]
            rw [CommWord.count_mul, CommWord.count_mul, CommWord.count_mul, hg_cnt, hq_cnt]
            simp only [mOut, mDC, count_msOfCounts, hmemF_iff x, cOut, cDC]
            split_ifs <;> omega) v
        have hw_gpq : w = g * (p * q) := CommWord.ext_count fun x ↦ by
          have h1 := hw_cnt x
          rw [CommWord.count_mul, CommWord.count_mul, hg_cnt, hp_cnt, hq_cnt]; omega
        have hB_gpq : AddIdempSemiring.natLE (w.eval v) (r₀.eval v + s₀.eval v) := by
          rw [AddIdempSemiring.natLE_iff, add_comm, hw_gpq, hr₀_sq, hs₀_sq]
          simp only [CommWord.eval_mul]
          rw [← left_distrib, ← left_distrib, hB]
        exact AddIdempSemiring.natLE_trans hB_gpq
          (AddIdempSemiring.add_natLE_add (factor_eval_natLE hA hr₀_fac v)
            (factor_eval_natLE hA hs₀_fac v))

/-- Semantic word-combination absorption law in any model of `sigmaP2`: if every variable occurs at
most twice in `r` and `s` and `combineWordMultiset r s ≠ 0`, then `r + s ≈ r + s + w` holds for
`w = combineCommWord r s hne`. -/
theorem satisfies_combineCommWord_absorb {S α : Type*} [str : addIdempSemiring.Structure S]
    [LinearOrder α] (hS : ∀ e ∈ sigmaP2, SatisfiesEquation S e.2.1 e.2.2)
    {r s : CommWord α} (hr : ∀ x, r.count x ≤ 2) (hs : ∀ x, s.count x ≤ 2)
    (hne : combineWordMultiset r s ≠ 0) :
    SatisfiesEquation S (AddIdempSemiring.addTerm r.toTerm s.toTerm)
      (AddIdempSemiring.addTerm (AddIdempSemiring.addTerm r.toTerm s.toTerm)
        (combineCommWord r s hne).toTerm) := by
  have hcomm : ∀ e ∈ commAiAxioms, SatisfiesEquation S e.2.1 e.2.2 := fun e he ↦
    hS e (by rw [sigmaP2_def, sigmaA_def]; exact
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)))
  have hEqA : SatisfiesEquation S eqA.2.1 eqA.2.2 :=
    hS eqA (by rw [sigmaP2_def, sigmaA_def]; exact
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hEqB : SatisfiesEquation S eqB.2.1 eqB.2.2 :=
    hS eqB (by rw [sigmaP2_def, sigmaA_def]; exact
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hEqP2 : SatisfiesEquation S (powerStabEq 2).2.1 (powerStabEq 2).2.2 :=
    hS (powerStabEq 2) (by rw [sigmaP2_def]; exact Finset.mem_insert_self _ _)
  obtain ⟨inst1, inst2, hstr, hsemi⟩ := exists_instances_of_satisfies_commAiAxioms hcomm
  subst hstr
  let _ := inst1
  let _ := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
  let _ := AddIdempSemiring.toStructure (S := S)
  let _ := AddIdempSemiring.instCompatibleToStructure (S := S)
  have hA : ∀ x y : S, x * y + x = x * y := satisfiesEquation_eqA_iff.mp hEqA
  have hB : ∀ x y : S, x * x + y * y + x * y = x * x + y * y := satisfiesEquation_eqB_iff.mp hEqB
  have hstab : ∀ x : S, powPos x 2 = powPos x 3 := (satisfiesEquation_powerStabEq_iff 2).mp hEqP2
  intro v
  simp only [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm]
  rw [eq_comm, add_comm, ← AddIdempSemiring.natLE_iff]
  exact combineCommWord_eval_natLE hA hB hstab hr hs hne v

/-- Syntactic word-combination absorption law derivable from `sigmaP2`: if every variable occurs at
most twice in `r` and `s` and `combineWordMultiset r s ≠ 0`, then `sigmaP2` syntactically derives
`r + s ≈ r + s + combineCommWord r s hne`. -/
theorem derives_sigmaP2_combineCommWord_absorb.{u} {α : Type u} [LinearOrder α]
    {r s : CommWord α} (hr : ∀ x, r.count x ≤ 2) (hs : ∀ x, s.count x ≤ 2)
    (hne : combineWordMultiset r s ≠ 0) :
    Derives (sigmaP2 : Set addIdempSemiring.FinEquation)
      (AddIdempSemiring.addTerm r.toTerm s.toTerm)
      (AddIdempSemiring.addTerm (AddIdempSemiring.addTerm r.toTerm s.toTerm)
        (combineCommWord r s hne).toTerm) := by
  rw [derives_iff_forall_modelsFinEquations.{0, 0, u, u}]
  intro B hB
  exact satisfies_combineCommWord_absorb
    (fun e he ↦ (mem_modelsFinEquations_iff.mp hB) e (Finset.mem_coe.mpr he)) hr hs hne

end WordCombination

/-! ### Finite Equational Basis for `varP 2` -/

section BasisVarPTwo

private def capTwoWord {n : ℕ} (w : CommWord (Fin n)) : CommWord (Fin n) :=
  ⟨∑ j : Fin n, Multiset.replicate (min (w.count j) 2) j, by
    obtain ⟨j₀, hj₀⟩ := w.content_nonempty
    have hpos := CommWord.mem_content_iff_count_pos.mp hj₀
    intro h0
    have hc := congrArg (fun m : Multiset (Fin n) ↦ m.count j₀) h0
    simp only [Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Multiset.count_zero] at hc
    omega⟩

private lemma count_capTwoWord {n : ℕ} (w : CommWord (Fin n)) (j : Fin n) :
    (capTwoWord w).count j = min (w.count j) 2 := by
  simp [CommWord.count_def, capTwoWord, Multiset.count_sum', Multiset.count_replicate]

private lemma count_capTwoWord_le_two {n : ℕ} (w : CommWord (Fin n)) (j : Fin n) :
    (capTwoWord w).count j ≤ 2 := by
  rw [count_capTwoWord]; exact Nat.min_le_right _ _

private lemma eval_capTwoWord_eq {n : ℕ} {S : Type*} [Semigroup S] [IsCommMul S]
    (hstab : ∀ x : S, powPos x 2 = powPos x 3) (w : CommWord (Fin n)) (v : Fin n → S) :
    (capTwoWord w).eval v = w.eval v :=
  eval_eq_of_min_count_two_eq hstab (fun j ↦ by rw [count_capTwoWord]; omega) v

private lemma exists_iterated_combineCommWord {n : ℕ} {S : Type*} [AddIdempSemiring S]
    [IsCommMul S] (hA : ∀ x y : S, x * y + x = x * y)
    (hB : ∀ x y : S, x * x + y * y + x * y = x * x + y * y)
    (hstab : ∀ x : S, powPos x 2 = powPos x 3)
    (w₀ : CommWord (Fin n)) (hw₀_le : ∀ j, w₀.count j ≤ 2)
    (j₀ : Fin n) (hj₀ : 2 ≤ w₀.count j₀)
    (L : List (CommWord (Fin n))) (hL_le : ∀ u ∈ L, ∀ j, u.count j ≤ 2) :
    ∃ wComb : CommWord (Fin n),
      (∀ j : Fin n, wComb.count j =
        if 2 ≤ w₀.count j ∨ ∃ u ∈ L, 2 ≤ u.count j then 2
        else if 1 ≤ w₀.count j ∧ ∀ u ∈ L, 1 ≤ u.count j then 1
        else 0) ∧
      ∀ (v : Fin n → S) (b : S),
        AddIdempSemiring.natLE (w₀.eval v) b →
        (∀ u ∈ L, AddIdempSemiring.natLE (u.eval v) b) →
        AddIdempSemiring.natLE (wComb.eval v) b := by
  induction L with
  | nil =>
    refine ⟨w₀, fun j ↦ ?_, fun _ _ hw₀ _ ↦ hw₀⟩
    have hj := hw₀_le j
    simp only [List.not_mem_nil, false_and, exists_false, or_false, IsEmpty.forall_iff,
      implies_true, and_true]
    split_ifs <;> omega
  | cons u₁ L' ih =>
    obtain ⟨w', hw'_cnt, hw'_le⟩ := ih (fun u hu ↦ hL_le u (List.mem_cons_of_mem _ hu))
    have hw'_le2 : ∀ j, w'.count j ≤ 2 := fun j ↦ by
      rw [hw'_cnt j]; split_ifs <;> omega
    have hw'_j₀ : 2 ≤ w'.count j₀ := by
      have hor : 2 ≤ w₀.count j₀ ∨ ∃ u ∈ L', 2 ≤ u.count j₀ := Or.inl hj₀
      rw [hw'_cnt j₀]
      split_ifs; omega
    have hne : combineWordMultiset w' u₁ ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun m ↦ m.count j₀) h0
      have hor : 2 ≤ w'.count j₀ ∨ 2 ≤ u₁.count j₀ := Or.inl hw'_j₀
      rw [count_combineWordMultiset] at hc
      split_ifs at hc
      exact (by decide : 2 ≠ 0) hc
    let wComb := combineCommWord w' u₁ hne
    refine ⟨wComb, fun j ↦ ?_, fun v b hw₀b hLb ↦ ?_⟩
    · let P2 : Prop := ∃ u ∈ L', 2 ≤ u.count j
      let P1 : Prop := ∀ u ∈ L', 1 ≤ u.count j
      have hex_L : (∃ u ∈ u₁ :: L', 2 ≤ u.count j) ↔ 2 ≤ u₁.count j ∨ P2 :=
        List.exists_mem_cons_iff _ _ _
      have hall_L : (∀ u ∈ u₁ :: L', 1 ≤ u.count j) ↔ 1 ≤ u₁.count j ∧ P1 :=
        List.forall_mem_cons
      have hcnt' := hw'_cnt j
      have hw₀j := hw₀_le j
      have hu₁_le := hL_le u₁ List.mem_cons_self j
      have hmem_w' : j ∈ w'.content ↔ 1 ≤ w'.count j := by
        rw [CommWord.mem_content_iff_count_pos]; omega
      have hmem_u₁ : j ∈ u₁.content ↔ 1 ≤ u₁.count j := by
        rw [CommWord.mem_content_iff_count_pos]; omega
      simp only [wComb, count_combineCommWord, hmem_w', hmem_u₁, hex_L, hall_L]
      change w'.count j = (if 2 ≤ w₀.count j ∨ P2 then 2
        else if 1 ≤ w₀.count j ∧ P1 then 1 else 0) at hcnt'
      by_cases hP2 : P2 <;> by_cases hP1 : P1 <;>
        simp only [hP2, hP1, or_true, or_false, and_true, and_false] at hcnt' ⊢ <;>
        split_ifs at hcnt' ⊢ <;> omega
    · have hw'b : AddIdempSemiring.natLE (w'.eval v) b :=
        hw'_le v b hw₀b (fun u hu ↦ hLb u (List.mem_cons_of_mem _ hu))
      have hu₁b : AddIdempSemiring.natLE (u₁.eval v) b := hLb u₁ List.mem_cons_self
      exact AddIdempSemiring.natLE_trans
        (combineCommWord_eval_natLE hA hB hstab hw'_le2 (hL_le u₁ List.mem_cons_self) hne v)
        (AddIdempSemiring.add_natLE_iff.mpr ⟨hw'b, hu₁b⟩)

private lemma satisfies_absorb_of_sigmaP2 {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    (hA : ∀ x y : S, x * y + x = x * y)
    (hB : ∀ x y : S, x * x + y * y + x * y = x * x + y * y)
    (hstab : ∀ x : S, powPos x 2 = powPos x 3)
    {n : ℕ} {u : addIdempSemiring.Term (Fin n)} {q : CommWord (Fin n)}
    (hmax : SatisfiesEquation MaxPlusNat u (AddIdempSemiring.addTerm u q.toTerm)) :
    SatisfiesEquation S u (AddIdempSemiring.addTerm u q.toTerm) := by
  classical
  obtain ⟨lam, hlam0, hsum1, hconv⟩ := (satisfies_maxPlusNat_absorb_iff_convex u q).mp hmax
  let I : Finset (CommWord (Fin n)) := (commWordSupport u).filter (fun w ↦ 0 < lam w)
  have hI_sub : I ⊆ commWordSupport u := Finset.filter_subset _ _
  have hI_pos : ∀ w ∈ I, 0 < lam w := fun w hw ↦ (Finset.mem_filter.mp hw).2
  have hsumI : ∑ w ∈ I, lam w = 1 := by
    rw [← hsum1]
    refine Finset.sum_subset hI_sub fun w hw hnotI ↦ ?_
    have hle0 : ¬ (0 < lam w) := fun hp ↦ hnotI (Finset.mem_filter.mpr ⟨hw, hp⟩)
    linarith [hlam0 w hw]
  have hI_ne : I.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsumI
    norm_num at hsumI
  have hconvI : ∀ j : Fin n, (q.count j : ℚ) ≤ ∑ w ∈ I, lam w * (w.count j : ℚ) := fun j ↦ by
    refine (hconv j).trans (le_of_eq ?_)
    refine (Finset.sum_subset hI_sub fun w hw hnotI ↦ ?_).symm
    have hle0 : ¬ (0 < lam w) := fun hp ↦ hnotI (Finset.mem_filter.mpr ⟨hw, hp⟩)
    have h0 : lam w = 0 := by linarith [hlam0 w hw]
    simp [h0]
  have hlin_all_one : ∀ (j : Fin n), 1 ≤ q.count j → (∀ w ∈ I, w.count j ≤ 1) →
      ∀ w ∈ I, 1 ≤ w.count j := by
    intro j hqj1 hle1 w₀ hw₀
    by_contra h0
    have hw₀0 : w₀.count j = 0 := by omega
    have hpos₀ : 0 < lam w₀ := hI_pos w₀ hw₀
    have hterm_le : ∀ w ∈ I.erase w₀, lam w * (w.count j : ℚ) ≤ lam w := fun w hw ↦ by
      have hwI := Finset.mem_of_mem_erase hw
      have hw1 : (w.count j : ℚ) ≤ 1 := by exact_mod_cast hle1 w hwI
      nlinarith [hI_pos w hwI]
    have hsum_er : ∑ w ∈ I.erase w₀, lam w * (w.count j : ℚ) ≤ ∑ w ∈ I.erase w₀, lam w :=
      Finset.sum_le_sum hterm_le
    have hsplit1 := (Finset.add_sum_erase I (fun w ↦ lam w * (w.count j : ℚ)) hw₀).symm
    have hsplit2 := (Finset.add_sum_erase I lam hw₀).symm
    have hq1 : (1 : ℚ) ≤ (q.count j : ℚ) := by exact_mod_cast hqj1
    have hcj : (q.count j : ℚ) ≤ ∑ w ∈ I, lam w * (w.count j : ℚ) := hconvI j
    simp only [hw₀0, Nat.cast_zero, mul_zero, zero_add] at hsplit1
    linarith
  intro v
  rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
    ← AddIdempSemiring.natLE_iff]
  by_cases hall_lin : ∀ w ∈ I, w.IsLinear
  · obtain ⟨w₀, hw₀I⟩ := hI_ne
    have hle1 : ∀ w ∈ I, ∀ j, w.count j ≤ 1 := fun w hw ↦
      CommWord.isLinear_iff_count_le_one.mp (hall_lin w hw)
    have hq_fac : q.IsFactorOf w₀ := by
      rw [CommWord.isFactorOf_iff_forall_count_le]
      intro j
      have hqj_le1 : q.count j ≤ 1 := by
        have hsum_le1 : ∑ w ∈ I, lam w * (w.count j : ℚ) ≤ ∑ w ∈ I, lam w :=
          Finset.sum_le_sum fun w hw ↦ by
            have hw1 : (w.count j : ℚ) ≤ 1 := by exact_mod_cast hle1 w hw j
            nlinarith [hI_pos w hw]
        have hqQ : (q.count j : ℚ) ≤ 1 := by linarith [hconvI j]
        exact_mod_cast hqQ
      rcases Nat.eq_zero_or_pos (q.count j) with h0 | hpos
      · omega
      · have h1 := hlin_all_one j hpos (fun w hw ↦ hle1 w hw j) w₀ hw₀I
        omega
    have hw₀_le_u : AddIdempSemiring.natLE (w₀.eval v) (u.realize v) := by
      rw [realize_eq_finsetSum_commWordSupport]
      exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) (CommWord.eval v)
        (hI_sub hw₀I)
    exact AddIdempSemiring.natLE_trans (factor_eval_natLE hA hq_fac v) hw₀_le_u
  · push Not at hall_lin
    obtain ⟨w₀, hw₀I, hnot_lin⟩ := hall_lin
    rw [CommWord.isLinear_iff_count_le_one] at hnot_lin
    push Not at hnot_lin
    obtain ⟨j₀, hj₀⟩ := hnot_lin
    let L : List (CommWord (Fin n)) := (I.erase w₀).toList.map capTwoWord
    have hj₀_cap : 2 ≤ (capTwoWord w₀).count j₀ := by rw [count_capTwoWord]; omega
    obtain ⟨wComb, hwComb_cnt, hwComb_le⟩ := exists_iterated_combineCommWord hA hB hstab
      (capTwoWord w₀) (count_capTwoWord_le_two w₀) j₀ hj₀_cap L
      (fun u' hu' ↦ by
        rcases List.mem_map.mp hu' with ⟨w', _, rfl⟩
        exact count_capTwoWord_le_two w')
    have hwComb_u : AddIdempSemiring.natLE (wComb.eval v) (u.realize v) := by
      refine hwComb_le v (u.realize v) ?_ fun u' hu' ↦ ?_
      · rw [eval_capTwoWord_eq hstab, realize_eq_finsetSum_commWordSupport]
        exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) (CommWord.eval v)
          (hI_sub hw₀I)
      · rcases List.mem_map.mp hu' with ⟨w', hw'L, rfl⟩
        have hw'I : w' ∈ I := Finset.mem_of_mem_erase (Finset.mem_toList.mp hw'L)
        rw [eval_capTwoWord_eq hstab, realize_eq_finsetSum_commWordSupport]
        exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) (CommWord.eval v)
          (hI_sub hw'I)
    have hComb_iff_two : ∀ j : Fin n,
        (2 ≤ (capTwoWord w₀).count j ∨ ∃ u' ∈ L, 2 ≤ u'.count j) ↔
          ∃ w ∈ I, 2 ≤ w.count j := fun j ↦ by
      constructor
      · rintro (h0 | ⟨_, hmem, h2⟩)
        · rw [count_capTwoWord] at h0
          exact ⟨w₀, hw₀I, by omega⟩
        · rcases List.mem_map.mp hmem with ⟨w', hw'L, rfl⟩
          rw [count_capTwoWord] at h2
          exact ⟨w', Finset.mem_of_mem_erase (Finset.mem_toList.mp hw'L), by omega⟩
      · rintro ⟨w', hw'I, h2⟩
        by_cases hww₀ : w' = w₀
        · subst hww₀; left; rw [count_capTwoWord]; omega
        · right
          refine ⟨capTwoWord w', List.mem_map.mpr ⟨w', Finset.mem_toList.mpr
            (Finset.mem_erase.mpr ⟨hww₀, hw'I⟩), rfl⟩, ?_⟩
          rw [count_capTwoWord]; omega
    have hComb_iff_one : ∀ j : Fin n,
        (1 ≤ (capTwoWord w₀).count j ∧ ∀ u' ∈ L, 1 ≤ u'.count j) ↔
          ∀ w ∈ I, 1 ≤ w.count j := fun j ↦ by
      constructor
      · rintro ⟨h0, hallL⟩ w' hw'I
        by_cases hww₀ : w' = w₀
        · subst hww₀; rw [count_capTwoWord] at h0; omega
        · have h1 := hallL (capTwoWord w') (List.mem_map.mpr ⟨w',
            Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hww₀, hw'I⟩), rfl⟩)
          rw [count_capTwoWord] at h1; omega
      · intro hallI
        refine ⟨by have := hallI w₀ hw₀I; rw [count_capTwoWord]; omega, fun u' hu' ↦ ?_⟩
        rcases List.mem_map.mp hu' with ⟨w', hw'L, rfl⟩
        have := hallI w' (Finset.mem_of_mem_erase (Finset.mem_toList.mp hw'L))
        rw [count_capTwoWord]; omega
    have hcapq_fac : (capTwoWord q).IsFactorOf wComb := by
      rw [CommWord.isFactorOf_iff_forall_count_le]
      intro j
      rw [count_capTwoWord, hwComb_cnt j]
      have hiff2 := hComb_iff_two j
      have hiff1 := hComb_iff_one j
      rcases Nat.eq_zero_or_pos (q.count j) with hq0 | hqpos
      · simp [hq0]
      · by_cases hex2 : ∃ w ∈ I, 2 ≤ w.count j
        · have hex2' := hiff2.mpr hex2
          split_ifs; omega
        · have hle1 : ∀ w ∈ I, w.count j ≤ 1 := fun w hw ↦ by
            by_contra hc; exact hex2 ⟨w, hw, by omega⟩
          have hqj_le1 : q.count j ≤ 1 := by
            have hsum_le1 : ∑ w ∈ I, lam w * (w.count j : ℚ) ≤ ∑ w ∈ I, lam w :=
              Finset.sum_le_sum fun w hw ↦ by
                have hw1 : (w.count j : ℚ) ≤ 1 := by exact_mod_cast hle1 w hw
                nlinarith [hI_pos w hw]
            have hqQ : (q.count j : ℚ) ≤ 1 := by linarith [hconvI j]
            exact_mod_cast hqQ
          have hall1 : ∀ w ∈ I, 1 ≤ w.count j := hlin_all_one j hqpos hle1
          have hnot2 : ¬ (2 ≤ (capTwoWord w₀).count j ∨ ∃ u' ∈ L, 2 ≤ u'.count j) :=
            mt hiff2.mp hex2
          have hall1' := hiff1.mpr hall1
          split_ifs; omega
    rw [← eval_capTwoWord_eq hstab q v]
    exact AddIdempSemiring.natLE_trans (factor_eval_natLE hA hcapq_fac v) hwComb_u

/-- The variety `varP 2` is defined by the finite axiom set `sigmaP2` (commutative ai-semiring
axioms, `eqA`, `eqB`, and `x^2 ≈ x^3`). -/
theorem varP_two_eq_aiVarietyModels :
    varP 2 = aiVarietyModels (sigmaP2 : Set addIdempSemiring.FinEquation) := by
  apply le_antisymm
  · rw [AiVariety.le_iff]
    intro B hB
    rw [varP_def, AiVariety.coe_inf, coe_aiVarietyModels] at hB
    rcases hB with ⟨hBM, hB2⟩
    have hBA : B ∈ varA := varM_le_varA hBM
    rw [varA_def, AiVariety.mem_iff, coe_aiVarietyModels, mem_modelsFinEquations_iff] at hBA
    rw [coe_aiVarietyModels, mem_modelsFinEquations_iff]
    intro e he
    rw [Finset.mem_coe, sigmaP2_def] at he
    rcases Finset.mem_insert.mp he with rfl | heA
    · exact (mem_modelsFinEquations_iff.mp hB2) (powerStabEq 2) rfl
    · exact hBA e (Finset.mem_coe.mpr heA)
  · rw [AiVariety.le_iff]
    intro B hB
    rw [coe_aiVarietyModels, mem_modelsFinEquations_iff] at hB
    rw [varP_def, AiVariety.coe_inf, coe_aiVarietyModels]
    refine ⟨?_, mem_modelsFinEquations_iff.mpr fun e he ↦ ?_⟩
    · have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
          (commAiAxioms : Set addIdempSemiring.FinEquation) :=
        mem_modelsFinEquations_iff.mpr fun e he ↦ hB e (Finset.mem_coe.mpr (by
          rw [sigmaP2_def, sigmaA_def]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_coe.mp he)))))
      have hEqA : SatisfiesEquation B eqA.2.1 eqA.2.2 :=
        hB eqA (Finset.mem_coe.mpr (by simp [sigmaP2_def, sigmaA_def]))
      have hEqB : SatisfiesEquation B eqB.2.1 eqB.2.2 :=
        hB eqB (Finset.mem_coe.mpr (by simp [sigmaP2_def, sigmaA_def]))
      have hEqP2 : SatisfiesEquation B (powerStabEq 2).2.1 (powerStabEq 2).2.2 :=
        hB (powerStabEq 2) (Finset.mem_coe.mpr (by simp [sigmaP2_def]))
      rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
      rcases B with ⟨β, str⟩
      dsimp only at inst1 inst2 hstr hsemi hEqA hEqB hEqP2 ⊢
      subst hstr
      let _ := inst1
      let _ := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
      let _ := AddIdempSemiring.toStructure (S := β)
      let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
      have hA : ∀ x y : β, x * y + x = x * y := satisfiesEquation_eqA_iff.mp hEqA
      have hB' : ∀ x y : β, x * x + y * y + x * y = x * x + y * y :=
        satisfiesEquation_eqB_iff.mp hEqB
      have hstab : ∀ x : β, powPos x 2 = powPos x 3 :=
        (satisfiesEquation_powerStabEq_iff 2).mp hEqP2
      rw [varM_def, coe_aiVarietyOf, AddIdempSemiring.mem_variety_iff]
      rintro ⟨n, t₁, t₂⟩ ht
      change SatisfiesEquation β t₁ t₂
      change SatisfiesEquation MaxPlusNat t₁ t₂ at ht
      rw [satisfiesEquation_iff_forall_commWordSupport_absorb] at ht ⊢
      exact ⟨fun w hw ↦ satisfies_absorb_of_sigmaP2 hA hB' hstab (ht.1 w hw),
        fun w hw ↦ satisfies_absorb_of_sigmaP2 hA hB' hstab (ht.2 w hw)⟩
    · rw [Set.mem_singleton_iff.mp he]
      exact hB (powerStabEq 2) (Finset.mem_coe.mpr (by simp [sigmaP2_def]))

/-- The subvariety `varP 2` is finitely based. -/
theorem isFinitelyBasedClass_varP_two : IsFinitelyBasedClass (varP 2 : AiClass) := by
  rw [varP_two_eq_aiVarietyModels, coe_aiVarietyModels]
  exact isFinitelyBasedClass_modelsFinEquations_of_finite sigmaP2.finite_toSet

end BasisVarPTwo

/-! ### Finite-Basis Classification, Strict Monotonicity, and Join of `varP k` -/

section ClassificationVarP

/-- Finite equational basis `sigmaP1` for `varP 1`, consisting of `commAiAxioms`, `powerStabEq 1`
(`x ≈ x^2`), and `eqA` (`xy + x ≈ xy`). -/
def sigmaP1 : Finset addIdempSemiring.FinEquation :=
  insert eqA (insert (powerStabEq 1) commAiAxioms)

/-- Definitional equality for `sigmaP1`. -/
theorem sigmaP1_def : sigmaP1 = insert eqA (insert (powerStabEq 1) commAiAxioms) := rfl

private lemma mul_eq_add_of_sigmaP1 {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    (hA : ∀ x y : S, x * y + x = x * y) (h1 : ∀ x : S, x = x * x) (x y : S) :
    x * y = x + y := by
  have hxy : (x + y) * (x + y) = x + y := (h1 (x + y)).symm
  have hexp : (x + y) * (x + y) = x * y := by
    rw [right_distrib, left_distrib, left_distrib, ← h1 x, ← h1 y, IsCommMul.mul_comm y x]
    have hx : x + x * y = x * y := by rw [add_comm, hA x y]
    have hy : x * y + y = x * y := by rw [IsCommMul.mul_comm x y, hA y x]
    rw [hx, hy, AddIdempSemiring.add_self]
  exact hexp.symm.trans hxy

private lemma eval_natLE_of_mul_eq_add {α S : Type*} [DecidableEq α] [AddIdempSemiring S]
    [IsCommMul S] (hmul : ∀ x y : S, x * y = x + y) (v : α → S) (b : S)
    {q : CommWord α} (hcontent : ∀ x ∈ q.content, AddIdempSemiring.natLE (v x) b) :
    AddIdempSemiring.natLE (q.eval v) b := by
  induction q using CommWord.recOnMul with
  | of a =>
    simpa only [CommWord.eval_of] using hcontent a (by simp)
  | mul q₁ q₂ ih₁ ih₂ =>
    rw [CommWord.eval_mul, hmul]
    exact AddIdempSemiring.add_natLE_iff.mpr
      ⟨ih₁ (fun x hx ↦ hcontent x (by simp [hx])),
       ih₂ (fun x hx ↦ hcontent x (by simp [hx]))⟩

/-- The variety `varP 1` is defined by the finite axiom set `sigmaP1` (under `x ≈ x^2`, `eqA`, and
distributivity, multiplication coincides with addition). -/
theorem varP_one_eq_aiVarietyModels :
    varP 1 = aiVarietyModels (sigmaP1 : Set addIdempSemiring.FinEquation) := by
  apply le_antisymm
  · rw [AiVariety.le_iff]
    intro B hB
    rw [varP_def, AiVariety.coe_inf, coe_aiVarietyModels] at hB
    rcases hB with ⟨hBM, hB1⟩
    have hBA : B ∈ varA := varM_le_varA hBM
    rw [varA_def, AiVariety.mem_iff, coe_aiVarietyModels, mem_modelsFinEquations_iff] at hBA
    rw [coe_aiVarietyModels, mem_modelsFinEquations_iff]
    intro e he
    rw [Finset.mem_coe, sigmaP1_def] at he
    rcases Finset.mem_insert.mp he with rfl | he1
    · exact hBA eqA (Finset.mem_coe.mpr (by simp [sigmaA_def]))
    · rcases Finset.mem_insert.mp he1 with rfl | hecomm
      · exact (mem_modelsFinEquations_iff.mp hB1) (powerStabEq 1) rfl
      · exact hBA e (Finset.mem_coe.mpr (by
          rw [sigmaA_def]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hecomm)))
  · rw [AiVariety.le_iff]
    intro B hB
    rw [coe_aiVarietyModels, mem_modelsFinEquations_iff] at hB
    rw [varP_def, AiVariety.coe_inf, coe_aiVarietyModels]
    refine ⟨?_, mem_modelsFinEquations_iff.mpr fun e he ↦ ?_⟩
    · have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
          (commAiAxioms : Set addIdempSemiring.FinEquation) :=
        mem_modelsFinEquations_iff.mpr fun e he ↦ hB e (Finset.mem_coe.mpr (by
          rw [sigmaP1_def]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp he))))
      have hEqA : SatisfiesEquation B eqA.2.1 eqA.2.2 :=
        hB eqA (Finset.mem_coe.mpr (by simp [sigmaP1_def]))
      have hEqP1 : SatisfiesEquation B (powerStabEq 1).2.1 (powerStabEq 1).2.2 :=
        hB (powerStabEq 1) (Finset.mem_coe.mpr (by simp [sigmaP1_def]))
      rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
      rcases B with ⟨β, str⟩
      dsimp only at inst1 inst2 hstr hsemi hEqA hEqP1 ⊢
      subst hstr
      let _ := inst1
      let _ := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
      let _ := AddIdempSemiring.toStructure (S := β)
      let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
      have hA : ∀ x y : β, x * y + x = x * y := satisfiesEquation_eqA_iff.mp hEqA
      have h1 : ∀ x : β, x = x * x := fun x ↦ by
        simpa using (satisfiesEquation_powerStabEq_iff 1).mp hEqP1 x
      have hmul : ∀ x y : β, x * y = x + y := mul_eq_add_of_sigmaP1 hA h1
      have habs : ∀ {n : ℕ} (u : addIdempSemiring.Term (Fin n)) (q : CommWord (Fin n)),
          SatisfiesEquation MaxPlusNat u (AddIdempSemiring.addTerm u q.toTerm) →
          SatisfiesEquation β u (AddIdempSemiring.addTerm u q.toTerm) := by
        intro n u q hmax v
        have hsub := content_subset_of_satisfies_maxPlusNat hmax
        rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
          ← AddIdempSemiring.natLE_iff]
        refine eval_natLE_of_mul_eq_add hmul v (u.realize v) fun x hx ↦ ?_
        have hxu : x ∈ u.varFinset := hsub hx
        rw [varFinset_eq_biUnion_content, Finset.mem_biUnion] at hxu
        obtain ⟨w, hwu, hxw⟩ := hxu
        have hfac : (CommWord.of x).IsFactorOf w := by
          rw [CommWord.isFactorOf_iff_forall_count_le]
          intro y; by_cases hyx : y = x
          · subst hyx; simpa using Nat.succ_le_of_lt (CommWord.mem_content_iff_count_pos.mp hxw)
          · simp [Ne.symm hyx]
        have hvw : AddIdempSemiring.natLE (v x) (w.eval v) := by
          simpa only [CommWord.eval_of] using factor_eval_natLE hA hfac v
        have hwu_le : AddIdempSemiring.natLE (w.eval v) (u.realize v) := by
          rw [realize_eq_finsetSum_commWordSupport]
          exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) (CommWord.eval v) hwu
        exact AddIdempSemiring.natLE_trans hvw hwu_le
      rw [varM_def, coe_aiVarietyOf, AddIdempSemiring.mem_variety_iff]
      rintro ⟨n, t₁, t₂⟩ ht
      change SatisfiesEquation β t₁ t₂
      change SatisfiesEquation MaxPlusNat t₁ t₂ at ht
      rw [satisfiesEquation_iff_forall_commWordSupport_absorb] at ht ⊢
      exact ⟨fun w hw ↦ habs t₁ w (ht.1 w hw), fun w hw ↦ habs t₂ w (ht.2 w hw)⟩
    · rw [Set.mem_singleton_iff.mp he]
      exact hB (powerStabEq 1) (Finset.mem_coe.mpr (by simp [sigmaP1_def]))

private lemma isFinitelyBasedClass_varP_one : IsFinitelyBasedClass (varP 1 : AiClass) := by
  rw [varP_one_eq_aiVarietyModels, coe_aiVarietyModels]
  exact isFinitelyBasedClass_modelsFinEquations_of_finite sigmaP1.finite_toSet

private lemma powPos_add_gen {M : Type*} [Semigroup M] (x : M) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) : powPos x (a + b) = powPos x a * powPos x b := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb) with ⟨d, rfl⟩
  induction d with
  | zero => simp [powPos_succ x ha]
  | succ d ih =>
    have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
    rw [show a + (d + 1 + 1) = (a + (d + 1)) + 1 by omega, powPos_succ x (by omega), ih hd1,
      powPos_succ x hd1, mul_assoc]

private lemma powPos_natLE_of_le_gen {S : Type*} [AddIdempSemiring S]
    (hA : ∀ a b : S, a * b + a = a * b) (x : S) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    AddIdempSemiring.natLE (powPos x a) (powPos x b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact AddIdempSemiring.natLE_refl _
  · rw [show b = a + (b - a) from (Nat.add_sub_of_le hab).symm, powPos_add_gen x ha (by omega),
      AddIdempSemiring.natLE_iff, add_comm]
    exact hA _ _

/-- For every `k ≥ 3`, `varD` is contained in `varP k`. -/
theorem varD_le_varP_of_three_le {k : ℕ} (hk : 3 ≤ k) : varD ≤ varP k := by
  rw [AiVariety.le_iff]
  intro B hB
  rw [varD_def, AiVariety.coe_inf, coe_aiVarietyModels] at hB
  rcases hB with ⟨hBM, hBD⟩
  have hBA : B ∈ varA := varM_le_varA hBM
  rw [varA_def, AiVariety.mem_iff, coe_aiVarietyModels] at hBA
  have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
      (commAiAxioms : Set addIdempSemiring.FinEquation) :=
    modelsFinEquations_anti (by
      rw [sigmaA_def]
      exact Finset.coe_subset.mpr (Finset.subset_insert _ _ |>.trans (Finset.subset_insert _ _)))
      hBA
  have hEqA : SatisfiesEquation B eqA.2.1 eqA.2.2 :=
    (mem_modelsFinEquations_iff.mp hBA) eqA (Finset.mem_coe.mpr (by simp [sigmaA_def]))
  have h3 : SatisfiesEquation B (greatestPowEq 3).2.1 (greatestPowEq 3).2.2 :=
    (mem_modelsFinEquations_iff.mp hBD) (greatestPowEq 3) (by simp)
  rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
  rw [varP_def, AiVariety.coe_inf, coe_aiVarietyModels]
  refine ⟨hBM, mem_modelsFinEquations_iff.mpr fun e he ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp he]
  rcases B with ⟨β, str⟩
  dsimp only at inst1 inst2 hstr hsemi hEqA h3 ⊢
  subst hstr
  let _ := inst1
  let _ := AddIdempSemiring.toStructure (S := β)
  let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
  have hA : ∀ a b : β, a * b + a = a * b := satisfiesEquation_eqA_iff.mp hEqA
  have h3' : ∀ x z : β, powPos x 3 + z = powPos x 3 :=
    (satisfiesEquation_greatestPowEq_iff 3).mp h3
  rw [satisfiesEquation_powerStabEq_iff]
  intro x
  refine AddIdempSemiring.natLE_antisymm
    (powPos_natLE_of_le_gen hA x (by omega) (Nat.le_succ k)) ?_
  have hle3 : AddIdempSemiring.natLE (powPos x (k + 1)) (powPos x 3) := by
    rw [AddIdempSemiring.natLE_iff, add_comm]
    exact h3' x (powPos x (k + 1))
  exact AddIdempSemiring.natLE_trans hle3 (powPos_natLE_of_le_gen hA x (by decide) hk)

/-- For `k ≥ 1`, the power-stabilization subvariety `varP k` is finitely based if and only if
`k ≤ 2`. -/
theorem isFinitelyBasedClass_varP_iff {k : ℕ} (hk : 1 ≤ k) :
    IsFinitelyBasedClass (varP k : AiClass) ↔ k ≤ 2 := by
  refine ⟨fun hfb ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hgt
    have hk3 : 3 ≤ k := by omega
    have hPM : varP k ≤ varM := by rw [varP_def]; exact inf_le_left
    exact not_isFinitelyBasedClass_of_varD_le_of_le_varM (varD_le_varP_of_three_le hk3) hPM hfb
  · have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · exact isFinitelyBasedClass_varP_one
    · exact isFinitelyBasedClass_varP_two

private lemma bundled_truncation_mem_varP {k : ℕ} (hk : 1 ≤ k) :
    AddIdempSemiring.bundled (Truncation k) ∈ varP k := by
  rw [varP_def, AiVariety.mem_iff, AiVariety.coe_inf, coe_aiVarietyModels]
  refine ⟨bundled_truncation_mem_varM k, mem_modelsFinEquations_iff.mpr fun e he ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp he]
  change SatisfiesEquation (Truncation k) (powerStabEq k).2.1 (powerStabEq k).2.2
  rw [satisfiesEquation_powerStabEq_iff]
  intro a; apply Truncation.ext; apply Fin.ext
  rw [Truncation.val_powPos a hk, Truncation.val_powPos a (by omega)]
  rcases Nat.eq_zero_or_pos a.val.1 with ha0 | hapos
  · simp [ha0]
  · have h1 : k ≤ k * a.val.1 := Nat.le_mul_of_pos_right k hapos
    have h2 : k ≤ (k + 1) * a.val.1 := h1.trans (Nat.mul_le_mul_right a.val.1 (Nat.le_succ k))
    rw [Nat.min_eq_right h1, Nat.min_eq_right h2]

private lemma aiVarietyOf_truncation_le_varP {k : ℕ} (hk : 1 ≤ k) :
    aiVarietyOf (Truncation k) ≤ varP k := by
  rw [AiVariety.le_iff, coe_aiVarietyOf, AddIdempSemiring.variety_def]
  have hcl := isEquationalVariety_iff_closed.mp (varP k).isEquationalVariety
  rw [classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2, Set.singleton_subset_iff]
  exact bundled_truncation_mem_varP hk

/-- For every `k ≥ 1`, `varP k < varP (k + 1)` strictly, separated by `Truncation (k + 1)`. -/
theorem varP_lt_varP_succ {k : ℕ} (hk : 1 ≤ k) : varP k < varP (k + 1) := by
  refine lt_of_le_not_ge ?_ ?_
  · rw [AiVariety.le_iff]
    intro B hB
    rw [varP_def, AiVariety.coe_inf, coe_aiVarietyModels] at hB ⊢
    rcases hB with ⟨hBM, hBk⟩
    refine ⟨hBM, mem_modelsFinEquations_iff.mpr fun e he ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp he]
    have hBA : B ∈ varA := varM_le_varA hBM
    rw [varA_def, AiVariety.mem_iff, coe_aiVarietyModels] at hBA
    have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
        (commAiAxioms : Set addIdempSemiring.FinEquation) :=
      modelsFinEquations_anti (by
        rw [sigmaA_def]
        exact Finset.coe_subset.mpr (Finset.subset_insert _ _ |>.trans (Finset.subset_insert _ _)))
        hBA
    have hk_eq : SatisfiesEquation B (powerStabEq k).2.1 (powerStabEq k).2.2 :=
      (mem_modelsFinEquations_iff.mp hBk) (powerStabEq k) rfl
    rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, _, hstr, _⟩
    rcases B with ⟨β, str⟩
    dsimp only at inst1 hstr hk_eq ⊢
    subst hstr
    let _ := inst1
    let _ := AddIdempSemiring.toStructure (S := β)
    let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
    have hstab : ∀ x : β, powPos x k = powPos x (k + 1) :=
      (satisfiesEquation_powerStabEq_iff k).mp hk_eq
    rw [satisfiesEquation_powerStabEq_iff]
    intro x
    rw [powPos_succ x hk, powPos_succ x (by omega), ← hstab x]
  · intro hle
    have hmem : AddIdempSemiring.bundled (Truncation (k + 1)) ∈ (varP k : AiClass) :=
      AiVariety.le_iff.mp hle (bundled_truncation_mem_varP (by omega))
    rw [varP_def, AiVariety.coe_inf, coe_aiVarietyModels] at hmem
    have hsat : SatisfiesEquation (Truncation (k + 1)) (powerStabEq k).2.1 (powerStabEq k).2.2 :=
      (mem_modelsFinEquations_iff.mp hmem.2) (powerStabEq k) rfl
    let one1 : Truncation (k + 1) := ⟨⟨1, by omega⟩⟩
    have hval := congrArg (fun t : Truncation (k + 1) ↦ t.val.1)
      ((satisfiesEquation_powerStabEq_iff k).mp hsat one1)
    rw [Truncation.val_powPos one1 hk, Truncation.val_powPos one1 (by omega)] at hval
    change min (k * 1) (k + 1) = min ((k + 1) * 1) (k + 1) at hval
    omega

private lemma varP_lt_varP_add_succ {a : ℕ} (ha : 1 ≤ a) (d : ℕ) :
    varP a < varP (a + (d + 1)) := by
  induction d with
  | zero => exact varP_lt_varP_succ ha
  | succ d ih =>
    rw [show a + (d + 1 + 1) = (a + (d + 1)) + 1 by omega]
    exact ih.trans (varP_lt_varP_succ (by omega))

/-- The family `varP` is strictly increasing on `{k : ℕ | 1 ≤ k}`. -/
theorem strictMonoOn_varP : StrictMonoOn varP (Set.Ici 1) := by
  intro a ha b _ hab
  rw [show b = a + ((b - a - 1) + 1) by omega]
  exact varP_lt_varP_add_succ ha (b - a - 1)

/-- The join `⨆_{k ≥ 1} varP k` in `AiVariety` equals `varM`. -/
theorem iSup_varP_eq_varM : (⨆ (k : ℕ) (_ : 1 ≤ k), varP k) = varM := by
  refine le_antisymm
    (iSup₂_le fun k _ ↦ by rw [varP_def]; exact inf_le_left) ?_
  rw [← iSup_aiVarietyOf_truncation_pos]
  exact iSup₂_mono fun k hk ↦ aiVarietyOf_truncation_le_varP hk

end ClassificationVarP

/-! ### Absence of Maximal Proper Subvarieties of `varM` -/

section NoMaximalSubvariety

/-- For every proper subvariety `V < varM`, there exists a variety `W` strictly between `V` and
`varM`. -/
theorem exists_strictly_between_varM {V : AiVariety} (hV : V < varM) :
    ∃ W : AiVariety, V < W ∧ W < varM := by
  obtain ⟨k, hk, hVk⟩ := le_varP_of_lt_varM hV
  refine ⟨varP (k + 1), lt_of_le_of_lt hVk (varP_lt_varP_succ hk), ?_⟩
  exact lt_of_lt_of_le (varP_lt_varP_succ (by omega)) (by rw [varP_def]; exact inf_le_left)

/-- No variety `V` is covered by `varM` in `AiVariety`. -/
theorem not_covBy_varM (V : AiVariety) : ¬ V ⋖ varM := by
  intro hcov
  obtain ⟨W, hVW, hWM⟩ := exists_strictly_between_varM hcov.lt
  exact hcov.2 hVW hWM

/-- The subvariety lattice `SubvarietyLattice varM` has no coatoms. -/
theorem not_isCoatom_subvarietyLattice_varM (V : SubvarietyLattice varM) : ¬ IsCoatom V := by
  intro hco
  have hne : V.1 ≠ varM := fun hEq ↦ hco.1 (Subtype.ext hEq)
  obtain ⟨W, hVW, hWM⟩ := exists_strictly_between_varM (lt_of_le_of_ne V.2 hne)
  have hW_top : (⟨W, hWM.le⟩ : SubvarietyLattice varM) = ⊤ := hco.2 ⟨W, hWM.le⟩ hVW
  exact hWM.ne (congrArg Subtype.val hW_top)

end NoMaximalSubvariety

end Papers.arxiv_2609_25843
