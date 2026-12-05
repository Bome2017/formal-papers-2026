module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wang, Guodong Zhou, "A Symmetric
   Counterexample to the Snashall--Solberg Conjecture", arXiv:2608.17706,
   https://arxiv.org/abs/2608.17706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17706.CohomologyToTarget
public import Papers.arxiv_2608_17706.KoszulPullback

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Bar-to-Koszul Monomial Evaluation and Surjectivity onto Target Algebras

This module computes `barToKoszul` on binary `(a, b)`-words and on `(a, …, a, c)`, evaluates the
signed shuffle sums of Koszul pullback cochains `koszulToHochschild`, constructs explicit Koszul
monomial cocycles `koszulBasisCochain`, and proves surjectivity of `cohomologyToTargetCharTwo` (when
`(2 : K) = 0`) and `cohomologyToTargetCharNeTwo` (when `(2 : K) ≠ 0`).

## Main definitions

* `Papers.arxiv_2608_17706.koszulBasisCochain`: Koszul `(m + 1)`-cochain supported at
  `koszulGenG K (m + 1) q₀` with value `e₁`.
* `Papers.arxiv_2608_17706.koszulMonomialCocycle`: Hochschild pullback cocycle representing the
  monomial `x^p y^q`.

## Main results

* `Papers.arxiv_2608_17706.eq_decide_countA_of_wordInv_eq_zero`,
  `Papers.arxiv_2608_17706.mem_shuffles_and_wordInv_eq_zero_iff`: unique inversion-free shuffle.
* `Papers.arxiv_2608_17706.barToKoszul_abTuple`,
  `Papers.arxiv_2608_17706.barToKoszul_aPowCTuple`: values of `barToKoszul` on basis words.
* `Papers.arxiv_2608_17706.shuffleSum_koszulToHochschild`,
  `Papers.arxiv_2608_17706.shuffleCoeff_koszulToHochschild`: shuffle coefficients of Koszul
  pullback cochains.
* `Papers.arxiv_2608_17706.cohomologyToTargetCharTwo_surjective`,
  `Papers.arxiv_2608_17706.cohomologyToTargetCharNeTwo_surjective`: surjectivity of the target
  homomorphisms in both characteristic regimes.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Supports `thm:xu-snashall` (`Counterexample.tex`, lines 86--100)
by proving surjectivity of the graded algebra map from `HH^*(A)` onto `K ⊕ K[x, y] y` and
`K ⊕ K[x^2, y^2] y^2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17706

open MulOpposite RingTheory

/-! ### 1. Values of `barToKoszul` on `(a, b)`-words and `(a, …, a, c)` -/

/-- Any `(a, b)`-word with zero inversions has all `a` (`false`) letters before all `b` (`true`)
letters. -/
theorem eq_decide_countA_of_wordInv_eq_zero {n : ℕ} {w : ABWord n} (hw : wordInv w = 0)
    (i : Fin n) : w i = decide (countA w ≤ (i : ℕ)) := by
  have hno : ∀ a b : Fin n, a < b → w a = true → w b = false → False := by
    intro a b hab ha hb
    have hmem : (a, b) ∈ Finset.univ.filter
        (fun ij : Fin n × Fin n ↦ ij.1 < ij.2 ∧ w ij.1 = true ∧ w ij.2 = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, ha, hb⟩
    rw [wordInv_def, Finset.card_eq_zero] at hw
    rw [hw] at hmem
    exact Finset.notMem_empty _ hmem
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ w j = false
  have hScard : S.card = countA w := (countA_def w).symm
  have hdown : ∀ j ∈ S, ∀ k : Fin n, (k : ℕ) ≤ (j : ℕ) → k ∈ S := by
    intro j hj k hkj
    have hwj : w j = false := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Nat.eq_or_lt_of_le hkj with h | h
    · rw [Fin.ext h]; exact hwj
    · cases hwk : w k
      · rfl
      · exact False.elim (hno k j (Fin.lt_def.mpr h) hwk hwj)
  have hsub : S ⊆ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < countA w := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    let f : Fin ((j : ℕ) + 1) → Fin n := fun m ↦ ⟨m.1, by omega⟩
    have hfinj : Function.Injective f := fun a b h ↦ Fin.ext (by simpa [f] using h)
    have hfsub : Finset.univ.map ⟨f, hfinj⟩ ⊆ S := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨m, _, rfl⟩
      exact hdown j hj (f m) (Nat.lt_succ_iff.mp m.isLt)
    have hcard := Finset.card_le_card hfsub
    rw [Finset.card_map, Finset.card_fin, hScard] at hcard
    exact Nat.lt_of_succ_le hcard
  have hfcard : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < countA w).card = countA w := by
    let g : Fin (countA w) → Fin n := fun m ↦ ⟨m.1, by have := countA_add_countB w; omega⟩
    have hginj : Function.Injective g := fun a b h ↦ Fin.ext (by simpa [g] using h)
    have hgeq : Finset.univ.map ⟨g, hginj⟩ =
        Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < countA w := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        Finset.mem_filter]
      exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ m.isLt, fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩⟩
    rw [← hgeq, Finset.card_map, Finset.card_fin]
  have hSeq : S = Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < countA w :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hfcard, hScard])
  have hiff : w i = false ↔ (i : ℕ) < countA w := by
    simpa [S] using congrArg (i ∈ ·) hSeq
  cases hwi : w i
  · have hlt : (i : ℕ) < countA w := hiff.mp hwi
    simp [Nat.not_le_of_lt hlt]
  · have hnlt : ¬ (i : ℕ) < countA w := fun h ↦ by simpa [hwi] using hiff.mpr h
    simp [Nat.le_of_not_lt hnlt]

/-- There is a unique `(p, q)`-shuffle of length `n = p + q` with zero inversions, namely
`fun i : Fin n ↦ decide (p ≤ (i : ℕ))`. -/
theorem mem_shuffles_and_wordInv_eq_zero_iff {n p q : ℕ} (hpq : p + q = n) (w : ABWord n) :
    (w ∈ shuffles n p q ∧ wordInv w = 0) ↔ w = fun i : Fin n ↦ decide (p ≤ (i : ℕ)) := by
  constructor
  · rintro ⟨hw, hinv⟩
    funext i
    rw [eq_decide_countA_of_wordInv_eq_zero hinv i, (mem_shuffles_iff.mp hw).1]
  · rintro rfl
    have hinv : wordInv (fun i : Fin n ↦ decide (p ≤ (i : ℕ))) = 0 := by
      rw [wordInv_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq, decide_eq_false_iff_not,
        not_le, true_and] at h
      have hlt : (a : ℕ) < (b : ℕ) := h.1
      omega
    have hcountA : countA (fun i : Fin n ↦ decide (p ≤ (i : ℕ))) = p := by
      rw [countA_def]
      let g : Fin p → Fin n := fun m ↦ ⟨m.1, by omega⟩
      have hginj : Function.Injective g := fun a b h ↦ Fin.ext (by simpa [g] using h)
      have hgeq : Finset.univ.map ⟨g, hginj⟩ =
          Finset.univ.filter fun i : Fin n ↦ decide (p ≤ (i : ℕ)) = false := by
        ext j
        simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
          Finset.mem_filter, decide_eq_false_iff_not, not_le]
        exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ m.isLt, fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩⟩
      rw [← hgeq, Finset.card_map, Finset.card_fin]
    have hcountB : countB (fun i : Fin n ↦ decide (p ≤ (i : ℕ))) = q := by
      have hsum := countA_add_countB (fun i : Fin n ↦ decide (p ≤ (i : ℕ)))
      omega
    exact ⟨mem_shuffles_iff.mpr ⟨hcountA, hcountB⟩, hinv⟩

/-- Explicit evaluation of `barToKoszul` on all `(a, b)`-words of positive length: it picks out
`koszulGenG` on the unique inversion-free word `a^p b^q` and vanishes on all others. -/
theorem barToKoszul_abTuple (K : Type*) [CommRing K] :
    ∀ (n : ℕ) (w : ABWord (n + 1)),
      barToKoszul K (n + 1) (abTuple K w) =
        if wordInv w = 0 then
          koszulGenG K (n + 1) ⟨countB w, by have := countA_add_countB w; omega⟩
        else 0
  | 0, w => by
    have hinv : wordInv w = 0 := by
      rw [wordInv_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      have : a = b := Fin.ext (by omega)
      subst this; exact (lt_irrefl a) h.1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hinv h), barToKoszul_succ, barToKoszul_zero_eq,
      smul_add]
    cases hw0 : w 0
    · have ha : abTuple K w 0 = XuSnashallAlgebra.a := by simp [hw0]
      have hcb : countB w = 0 := by
        rw [countB_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hi0 : i = 0 := Fin.ext (by omega)
        subst hi0; simp [hw0] at hi
      rw [ha, a_smul_koszulGen0₂, add_zero, ← koszulGenG_zero K 0, ← koszulGen0orG_def,
        koszulHomotopy_a_gen0orG]
      congr 1; ext; simpa using hcb.symm
    · have hb : abTuple K w 0 = XuSnashallAlgebra.b := by simp [hw0]
      have hcb : countB w = 1 := by
        rw [countB_def]
        have hfilt : (Finset.univ.filter fun i : Fin (0 + 1) ↦ w i = true) = Finset.univ := by
          ext i
          have hi0 : i = 0 := Fin.ext (by omega)
          subst hi0; simp [hw0]
        rw [hfilt, Finset.card_fin]
      rw [hb, b_smul_koszulGen0₂, add_zero, ← koszulGenG_zero K 0, ← koszulGen0orG_def,
        koszulHomotopy_b_gen0orG]
      simp [hcb]
  | m + 1, w => by
    let u : ABWord (m + 1) := Fin.tail w
    have hw_eq : w = Fin.cons (w 0) u := (Fin.cons_self_tail w).symm
    have ih := barToKoszul_abTuple K m u
    rw [barToKoszul_succ, abTuple_tail, ih]
    by_cases hu : wordInv u = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]
      cases hw0 : w 0
      · have hw_inv : wordInv w = 0 := by rw [hw_eq, hw0, wordInv_cons_false, hu]
        have hw_cb : countB w = countB u := by rw [hw_eq, hw0, countB_cons_false]
        have ha : abTuple K w 0 = XuSnashallAlgebra.a := by simp [hw0]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw_inv h), ha, ← koszulGen0orG_def,
          koszulHomotopy_a_gen0orG]
        congr 1; ext; exact hw_cb.symm
      · have hw_inv : wordInv w = countA u := by
          rw [hw_eq, hw0, wordInv_cons_true, hu, add_zero]
        have hw_cb : countB w = countB u + 1 := by rw [hw_eq, hw0, countB_cons_true]
        have hsum := countA_add_countB u
        have hiff : wordInv w = 0 ↔ countB u = m + 1 := by omega
        have hb : abTuple K w 0 = XuSnashallAlgebra.b := by simp [hw0]
        rw [hb, ← koszulGen0orG_def, koszulHomotopy_b_gen0orG]
        by_cases hbu : countB u = m + 1
        · have hwinv : wordInv w = 0 := hiff.mpr hbu
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbu h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hwinv h)]
          congr 1; ext; exact hw_cb.symm
        · have hwinv : wordInv w ≠ 0 := fun h ↦ hbu (hiff.mp h)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hbu),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hwinv)]
    · have hwinv : wordInv w ≠ 0 := by
        rw [hw_eq]
        cases hw0 : w 0
        · rw [wordInv_cons_false]; exact hu
        · rw [wordInv_cons_true]; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu), smul_zero, map_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hwinv)]

private theorem tail_aPowCTuple (K : Type*) [CommRing K] (m : ℕ) :
    Fin.tail (aPowCTuple K (m + 1)) = aPowCTuple K m := by
  funext i
  cases i using Fin.lastCases with
  | cast j =>
    change aPowCTuple K (m + 1) j.castSucc.succ = aPowCTuple K m j.castSucc
    rw [Fin.succ_castSucc, aPowCTuple_castSucc, aPowCTuple_castSucc]
  | last =>
    change aPowCTuple K (m + 1) (Fin.last m).succ = aPowCTuple K m (Fin.last m)
    rw [Fin.succ_last, aPowCTuple_last, aPowCTuple_last]

/-- `barToKoszul K (n + 1)` evaluates on `(a, …, a, c)` to the Koszul generator `k_{n + 1}`. -/
theorem barToKoszul_aPowCTuple (K : Type*) [CommRing K] :
    ∀ n : ℕ, barToKoszul K (n + 1) (aPowCTuple K n) = koszulGenK K (n + 1)
  | 0 => by
    rw [barToKoszul_succ, barToKoszul_zero_eq, smul_add]
    have hc : aPowCTuple K 0 0 = XuSnashallAlgebra.c := by simpa using aPowCTuple_last K 0
    rw [hc, c_smul_koszulGen0₁, zero_add (XuSnashallAlgebra.c (K := K) • koszulGen0₂ K)]
    exact koszulHomotopy_c_gen0₂ K
  | m + 1 => by
    rw [barToKoszul_succ, tail_aPowCTuple, barToKoszul_aPowCTuple K m]
    have ha : aPowCTuple K (m + 1) 0 = XuSnashallAlgebra.a := by
      simpa using aPowCTuple_castSucc K (m + 1) 0
    rw [ha, koszulHomotopy_a_genK]

/-! ### 2. Shuffle evaluations of Koszul pullback cochains -/

/-- The `(p, q)`-shuffle sum of `koszulToHochschild K (m + 1) g` extracts the `q`-th
`g_{p, q}` coordinate `(g.rep.1 ⟨q, _⟩).1`. -/
theorem shuffleSum_koszulToHochschild (K : Type*) [CommRing K] {m p q : ℕ}
    (hpq : p + q = m + 1) (g : KoszulCochain K (m + 1)) :
    shuffleSum p q (koszulToHochschild K (m + 1) g) = (g.rep.1 ⟨q, by omega⟩).1 := by
  let w₀ : ABWord (m + 1) := fun i ↦ decide (p ≤ (i : ℕ))
  obtain ⟨hw₀_mem, hw₀_inv⟩ := (mem_shuffles_and_wordInv_eq_zero_iff hpq w₀).mpr rfl
  have hw₀_cb : countB w₀ = q := (mem_shuffles_iff.mp hw₀_mem).2
  rw [shuffleSum_def, Finset.sum_eq_single w₀]
  · rw [hw₀_inv, pow_zero, one_smul, koszulToHochschild_apply, barToKoszul_abTuple,
      ite_eq_left_iff.mpr (fun h ↦ absurd hw₀_inv h)]
    have hq : (⟨countB w₀, by have := countA_add_countB w₀; omega⟩ : Fin (m + 2)) =
        ⟨q, by omega⟩ := Fin.ext hw₀_cb
    rw [hq, koszulCochainEval_koszulGenG]
  · intro w hw hne
    have hinv : wordInv w ≠ 0 := fun h ↦
      hne ((mem_shuffles_and_wordInv_eq_zero_iff hpq w).mp ⟨hw, h⟩)
    rw [koszulToHochschild_apply, barToKoszul_abTuple, ite_eq_right_iff.mpr (fun h ↦ absurd h hinv),
      map_zero, smul_zero]
  · intro hnot; exact absurd hw₀_mem hnot

/-- The `(p, q)`-shuffle scalar coefficient of `koszulToHochschild K (m + 1) g` equals the
`e₁`-component of `(g.rep.1 ⟨q, _⟩).1`. -/
theorem shuffleCoeff_koszulToHochschild (K : Type*) [CommRing K] {m p q : ℕ}
    (hpq : p + q = m + 1) (g : KoszulCochain K (m + 1)) :
    shuffleCoeff p q (koszulToHochschild K (m + 1) g) =
      (xuSnashallModelEquiv K (g.rep.1 ⟨q, by omega⟩).1).e1 := by
  rw [shuffleCoeff_def, shuffleSum_koszulToHochschild K hpq g, vertexOneProj_apply]

/-! ### 3. Koszul monomial cocycles and surjectivity onto target algebras -/

/-- Koszul `(m + 1)`-cochain sending `koszulGenG K (m + 1) q₀ ↦ e₁` and all other generators to
`0`. -/
noncomputable def koszulBasisCochain (K : Type*) [CommRing K] (m : ℕ) (q₀ : Fin (m + 2)) :
    KoszulCochain K (m + 1) :=
  ⟨(fun q ↦ if q = q₀ then ⟨XuSnashallAlgebra.e₁, by simp⟩ else 0, 0)⟩

@[simp] theorem koszulBasisCochain_rep_fst {K : Type*} [CommRing K] (m : ℕ)
    (q₀ q : Fin (m + 2)) :
    ((koszulBasisCochain K m q₀).rep.1 q).1 = if q = q₀ then XuSnashallAlgebra.e₁ else 0 := by
  by_cases h : q = q₀ <;> simp [koszulBasisCochain, h]

@[simp] theorem koszulBasisCochain_rep_snd {K : Type*} [CommRing K] (m : ℕ) (q₀ : Fin (m + 2)) :
    (koszulBasisCochain K m q₀).rep.2.1 = 0 := by rfl

private theorem zsmul_negOnePow_add_negOnePow_eq_zero_of_two_eq_zero {K : Type*} [CommRing K]
    (h2 : (2 : K) = 0) (u v : ℕ) (x : XuSnashallAlgebra K) :
    ((-1 : ℤ) ^ u + (-1 : ℤ) ^ v) • x = 0 := by
  have h2x : (2 : ℤ) • x = 0 := by
    rw [← Int.cast_smul_eq_zsmul K, Int.cast_two, h2, zero_smul]
  rcases Nat.even_or_odd u with hu | hu <;> rcases Nat.even_or_odd v with hv | hv
  · rw [hu.neg_one_pow, hv.neg_one_pow]; exact h2x
  · rw [hu.neg_one_pow, hv.neg_one_pow, add_neg_cancel, zero_smul]
  · rw [hu.neg_one_pow, hv.neg_one_pow, neg_add_cancel, zero_smul]
  · rw [hu.neg_one_pow, hv.neg_one_pow, show (-1 : ℤ) + -1 = -(2 : ℤ) by rfl, neg_smul, h2x,
      neg_zero]

private theorem koszulCochainEval_koszulBasisCochain_genK {K : Type*} [CommRing K]
    (m : ℕ) {q₀ : Fin (m + 2)} (hq0 : 1 ≤ (q₀ : ℕ)) :
    koszulCochainEval K (m + 1) (koszulBasisCochain K m q₀)
      (koszulDiff K (m + 1) (koszulGenK K (m + 2))) = 0 := by
  have hne0 : (0 : Fin (m + 2)) ≠ q₀ := fun h ↦ by
    have h0 : ((0 : Fin (m + 2)) : ℕ) = 0 := Fin.val_zero _
    have hval := congrArg Fin.val h
    omega
  rw [koszulDiff_koszulGenK_succ, map_add, map_zsmul, koszulCochainEval_smul_left,
    koszulCochainEval_smul_right, koszulCochainEval_koszulGenK, koszulCochainEval_koszulGenG,
    koszulBasisCochain_rep_snd, koszulBasisCochain_rep_fst,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
  simp

private theorem koszulCochainEval_koszulBasisCochain_genG {K : Type*} [CommRing K]
    (m : ℕ) (q₀ : Fin (m + 2)) (r : Fin (m + 3)) :
    koszulCochainEval K (m + 1) (koszulBasisCochain K m q₀)
        (koszulDiff K (m + 1) (koszulGenG K (m + 2) r)) =
      (if (r : ℕ) = (q₀ : ℕ) then
        (1 + (-1 : ℤ) ^ (m + 2 + (q₀ : ℕ))) • (XuSnashallAlgebra.a : XuSnashallAlgebra K) else 0) +
      (if (r : ℕ) = (q₀ : ℕ) + 1 then
        ((-1 : ℤ) ^ (m + 1 - (q₀ : ℕ)) + (-1 : ℤ) ^ (m + 2)) •
          (XuSnashallAlgebra.b : XuSnashallAlgebra K) else 0) := by
  rw [koszulDiff_koszulGenG, map_add]
  congr 1
  · by_cases hr : (r : ℕ) < m + 1 + 1
    · rw [dite_eq_left hr, map_add, map_zsmul, koszulCochainEval_smul_left,
        koszulCochainEval_smul_right, koszulGen0orG_def, koszulCochainEval_koszulGenG,
        koszulBasisCochain_rep_fst]
      by_cases heq : (r : ℕ) = (q₀ : ℕ)
      · have hfin : (⟨(r : ℕ), hr⟩ : Fin (m + 2)) = q₀ := Fin.ext heq
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfin h), ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
          XuSnashallAlgebra.a_mul_e₁, XuSnashallAlgebra.e₁_mul_a]
        conv_lhs => arg 1; rw [← one_zsmul (XuSnashallAlgebra.a : XuSnashallAlgebra K)]
        rw [← add_smul, heq]
      · have hfin : (⟨(r : ℕ), hr⟩ : Fin (m + 2)) ≠ q₀ := fun h ↦ heq (congrArg Fin.val h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfin),
          ite_eq_right_iff.mpr (fun h ↦ absurd h heq), mul_zero, zero_mul, smul_zero, add_zero]
    · have hne : (r : ℕ) ≠ (q₀ : ℕ) := by have := q₀.isLt; omega
      rw [dite_eq_right hr, map_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  · by_cases hr0 : 0 < (r : ℕ)
    · rw [dite_eq_left hr0, map_add, map_zsmul, map_zsmul, koszulCochainEval_smul_left,
        koszulCochainEval_smul_right, koszulGen0orG_def, koszulCochainEval_koszulGenG,
        koszulBasisCochain_rep_fst]
      by_cases heq : (r : ℕ) = (q₀ : ℕ) + 1
      · have hlt : (r : ℕ) - 1 < m + 2 := by have := r.isLt; omega
        have hfin : (⟨(r : ℕ) - 1, hlt⟩ : Fin (m + 2)) = q₀ := Fin.ext (by dsimp; omega)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfin h), ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
          XuSnashallAlgebra.b_mul_e₁, XuSnashallAlgebra.e₁_mul_b, ← add_smul,
          show m + 1 + 1 - (r : ℕ) = m + 1 - (q₀ : ℕ) by omega,
          congrArg ((-1 : ℤ) ^ ·) (Nat.add_assoc m 1 1)]
      · have hlt : (r : ℕ) - 1 < m + 2 := by have := r.isLt; omega
        have hfin : (⟨(r : ℕ) - 1, hlt⟩ : Fin (m + 2)) ≠ q₀ := fun h ↦ by
          have hval : ((⟨(r : ℕ) - 1, hlt⟩ : Fin (m + 2)) : ℕ) = (q₀ : ℕ) := congrArg Fin.val h
          dsimp at hval; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfin),
          ite_eq_right_iff.mpr (fun h ↦ absurd h heq), mul_zero, zero_mul, smul_zero, smul_zero,
          add_zero]
    · have hne : (r : ℕ) ≠ (q₀ : ℕ) + 1 := by omega
      rw [dite_eq_right hr0, map_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

/-- In characteristic `2`, `koszulBasisCochain K m q₀` is a Koszul cocycle whenever `1 ≤ q₀`. -/
theorem koszulCoboundary_koszulBasisCochain_eq_zero_of_two_eq_zero {K : Type*} [CommRing K]
    (h2 : (2 : K) = 0) (m : ℕ) {q₀ : Fin (m + 2)} (hq0 : 1 ≤ (q₀ : ℕ)) :
    koszulCoboundary K (m + 1) (koszulBasisCochain K m q₀) = 0 := by
  apply KoszulCochain.ext; apply Prod.ext
  · funext r; apply Subtype.ext
    rw [KoszulCochain.rep_succ_zero, Prod.fst_zero, Pi.zero_apply, ZeroMemClass.coe_zero,
      ← koszulCochainEval_koszulGenG, koszulCochainEval_koszulCoboundary,
      koszulCochainEval_koszulBasisCochain_genG]
    have ha : (1 + (-1 : ℤ) ^ (m + 2 + (q₀ : ℕ))) •
        (XuSnashallAlgebra.a : XuSnashallAlgebra K) = 0 := by
      rw [← pow_zero (-1 : ℤ)]
      exact zsmul_negOnePow_add_negOnePow_eq_zero_of_two_eq_zero h2 0 (m + 2 + (q₀ : ℕ)) _
    have hb : ((-1 : ℤ) ^ (m + 1 - (q₀ : ℕ)) + (-1 : ℤ) ^ (m + 2)) •
        (XuSnashallAlgebra.b : XuSnashallAlgebra K) = 0 :=
      zsmul_negOnePow_add_negOnePow_eq_zero_of_two_eq_zero h2 (m + 1 - (q₀ : ℕ)) (m + 2) _
    rw [ha, hb, ite_self, ite_self, add_zero, smul_zero]
  · apply Subtype.ext
    rw [KoszulCochain.rep_succ_zero, Prod.snd_zero, ZeroMemClass.coe_zero,
      ← koszulCochainEval_koszulGenK, koszulCochainEval_koszulCoboundary,
      koszulCochainEval_koszulBasisCochain_genK m hq0, smul_zero]

/-- In arbitrary characteristic, `koszulBasisCochain K m q₀` is a Koszul cocycle whenever both `p`
and `q₀` are even and `1 ≤ q₀`. -/
theorem koszulCoboundary_koszulBasisCochain_eq_zero_of_even {K : Type*} [CommRing K]
    (m : ℕ) {q₀ : Fin (m + 2)} (hq0 : 1 ≤ (q₀ : ℕ))
    (hp : Even (m + 1 - (q₀ : ℕ))) (hq : Even (q₀ : ℕ)) :
    koszulCoboundary K (m + 1) (koszulBasisCochain K m q₀) = 0 := by
  apply KoszulCochain.ext; apply Prod.ext
  · funext r; apply Subtype.ext
    rw [KoszulCochain.rep_succ_zero, Prod.fst_zero, Pi.zero_apply, ZeroMemClass.coe_zero,
      ← koszulCochainEval_koszulGenG, koszulCochainEval_koszulCoboundary,
      koszulCochainEval_koszulBasisCochain_genG]
    have hq_le : (q₀ : ℕ) ≤ m + 1 := Nat.lt_succ_iff.mp q₀.isLt
    have hodd1 : Odd (m + 2 + (q₀ : ℕ)) := by
      have hev : Even ((m + 1 - (q₀ : ℕ)) + 2 * (q₀ : ℕ)) := hp.add (even_two_mul _)
      rw [show m + 2 + (q₀ : ℕ) = (m + 1 - (q₀ : ℕ)) + 2 * (q₀ : ℕ) + 1 by omega]
      exact hev.add_one
    have hodd2 : Odd (m + 2) := by
      have hev : Even ((m + 1 - (q₀ : ℕ)) + (q₀ : ℕ)) := hp.add hq
      rw [show m + 2 = (m + 1 - (q₀ : ℕ)) + (q₀ : ℕ) + 1 by omega]
      exact hev.add_one
    rw [hodd1.neg_one_pow, add_neg_cancel, zero_smul, hp.neg_one_pow, hodd2.neg_one_pow,
      add_neg_cancel, zero_smul, ite_self, ite_self, add_zero, smul_zero]
  · apply Subtype.ext
    rw [KoszulCochain.rep_succ_zero, Prod.snd_zero, ZeroMemClass.coe_zero,
      ← koszulCochainEval_koszulGenK, koszulCochainEval_koszulCoboundary,
      koszulCochainEval_koszulBasisCochain_genK m hq0, smul_zero]

private noncomputable def castHochschildCochain {K : Type*} [CommRing K] {m n : ℕ} (h : m = n)
    (f : HochschildCochain K (XuSnashallAlgebra K) m) :
    HochschildCochain K (XuSnashallAlgebra K) n := by
  subst h; exact f

private theorem shuffleCoeff_castHochschildCochain {K : Type*} [CommRing K] {m n : ℕ}
    (h : m = n) (f : HochschildCochain K (XuSnashallAlgebra K) m) (p' q' : ℕ) :
    shuffleCoeff p' q' (castHochschildCochain h f) = shuffleCoeff p' q' f := by
  subst h; rfl

private theorem hochschildCoboundaryDeg_castHochschildCochain {K : Type*} [CommRing K] {m n : ℕ}
    (h : m = n) {f : HochschildCochain K (XuSnashallAlgebra K) m}
    (hf : hochschildCoboundaryDeg K (XuSnashallAlgebra K) m f = 0) :
    hochschildCoboundaryDeg K (XuSnashallAlgebra K) n (castHochschildCochain h f) = 0 := by
  subst h; exact hf

/-- Pullback Hochschild `(p + q)`-cochain representing the monomial `x^p y^q` (for `q ≥ 1`). -/
noncomputable def koszulMonomialCocycle (K : Type*) [CommRing K] (p q : ℕ) (hq : 1 ≤ q) :
    HochschildCochain K (XuSnashallAlgebra K) (p + q) :=
  castHochschildCochain (by omega : (p + q - 1) + 1 = p + q)
    (koszulToHochschild K ((p + q - 1) + 1) (koszulBasisCochain K (p + q - 1) ⟨q, by omega⟩))

private theorem shuffleCoeff_koszulMonomialCocycle (K : Type*) [CommRing K] {p q : ℕ}
    (hq : 1 ≤ q) (p' q' : ℕ) (hpq' : p' + q' = p + q) :
    shuffleCoeff p' q' (koszulMonomialCocycle K p q hq) =
      if p' = p ∧ q' = q then 1 else 0 := by
  rw [koszulMonomialCocycle, shuffleCoeff_castHochschildCochain,
    shuffleCoeff_koszulToHochschild K (by omega : p' + q' = (p + q - 1) + 1),
    koszulBasisCochain_rep_fst]
  by_cases hqeq : q' = q
  · have hpeq : p' = p := by omega
    have hfin : (⟨q', by omega⟩ : Fin ((p + q - 1) + 2)) = ⟨q, by omega⟩ := Fin.ext hqeq
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfin h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hpeq, hqeq⟩ h), xuSnashallModelEquiv_e₁]
    simp
  · have hfin : (⟨q', by omega⟩ : Fin ((p + q - 1) + 2)) ≠ ⟨q, by omega⟩ :=
      fun h ↦ hqeq (congrArg Fin.val h)
    have hnot : ¬ (p' = p ∧ q' = q) := fun h ↦ hqeq h.2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfin), ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      map_zero]
    simp

/-- When `(2 : K) = 0`, every monomial `targetCharTwoMonomial K p q hq` lies in the range of
`cohomologyToTargetCharTwo K`. -/
theorem targetCharTwoMonomial_mem_range_cohomologyToTargetCharTwo {K : Type*} [CommRing K]
    [IsCancelMulZero K] (h2 : (2 : K) = 0) (p q : ℕ) (hq : 1 ≤ q) :
    targetCharTwoMonomial K p q hq ∈ Set.range (cohomologyToTargetCharTwo K) := by
  have hcob_aux : hochschildCoboundaryDeg K (XuSnashallAlgebra K) ((p + q - 1) + 1)
      (koszulToHochschild K ((p + q - 1) + 1)
        (koszulBasisCochain K (p + q - 1) ⟨q, by omega⟩)) = 0 := by
    rw [hochschildCoboundaryDeg_koszulToHochschild,
      koszulCoboundary_koszulBasisCochain_eq_zero_of_two_eq_zero h2 (p + q - 1) hq, map_zero]
  have hcob : hochschildCoboundaryDeg K (XuSnashallAlgebra K) (p + q)
      (koszulMonomialCocycle K p q hq) = 0 :=
    hochschildCoboundaryDeg_castHochschildCochain _ hcob_aux
  refine ⟨HochschildCohomology.mkDeg (p + q) (koszulMonomialCocycle K p q hq) hcob, ?_⟩
  exact cohomologyToTargetCharTwo_mkDeg_eq_monomial hq hcob
    (shuffleCoeff_koszulMonomialCocycle K hq)

/-- When `(2 : K) = 0`, `cohomologyToTargetCharTwo K` is surjective onto
`XuSnashallTargetCharTwo K`. -/
theorem cohomologyToTargetCharTwo_surjective {K : Type*} [CommRing K] [IsCancelMulZero K]
    (h2 : (2 : K) = 0) : Function.Surjective (cohomologyToTargetCharTwo K) := by
  intro y
  have hy : y ∈ (cohomologyToTargetCharTwo K).toAlgHom.range := by
    have hspan := span_targetCharTwoMonomial_eq_top K
    have hsub : Submodule.span K
        (insert (1 : XuSnashallTargetCharTwo K)
          {z | ∃ (p q : ℕ) (hq : 1 ≤ q), z = targetCharTwoMonomial K p q hq}) ≤
        (cohomologyToTargetCharTwo K).toAlgHom.range.toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro z (rfl | ⟨p, q, hq, rfl⟩)
      · exact ⟨1, map_one _⟩
      · exact targetCharTwoMonomial_mem_range_cohomologyToTargetCharTwo h2 p q hq
    rw [hspan] at hsub
    exact hsub trivial
  exact hy

/-- In arbitrary characteristic, every monomial `targetCharNeTwoMonomial K i j hj` (`x^{2i} y^{2j}`)
lies in the range of `cohomologyToTargetCharNeTwo K h2`. -/
theorem targetCharNeTwoMonomial_mem_range_cohomologyToTargetCharNeTwo {K : Type*} [CommRing K]
    [IsCancelMulZero K] (h2 : (2 : K) ≠ 0) (i j : ℕ) (hj : 1 ≤ j) :
    targetCharNeTwoMonomial K i j hj ∈ Set.range (cohomologyToTargetCharNeTwo K h2) := by
  have hj2 : 2 * j ≤ 2 * i + 2 * j := by omega
  have hj1 : 1 ≤ 2 * j := by omega
  have hcob_aux : hochschildCoboundaryDeg K (XuSnashallAlgebra K) ((2 * i + 2 * j - 1) + 1)
      (koszulToHochschild K ((2 * i + 2 * j - 1) + 1)
        (koszulBasisCochain K (2 * i + 2 * j - 1) ⟨2 * j, by omega⟩)) = 0 := by
    rw [hochschildCoboundaryDeg_koszulToHochschild,
      koszulCoboundary_koszulBasisCochain_eq_zero_of_even (2 * i + 2 * j - 1)
        (show 1 ≤ ((⟨2 * j, by omega⟩ : Fin ((2 * i + 2 * j - 1) + 2)) : ℕ) by dsimp; omega)
        ⟨i, by dsimp; omega⟩ ⟨j, by dsimp; omega⟩,
      map_zero]
  have hcob : hochschildCoboundaryDeg K (XuSnashallAlgebra K) (2 * i + 2 * j)
      (koszulMonomialCocycle K (2 * i) (2 * j) hj1) = 0 :=
    hochschildCoboundaryDeg_castHochschildCochain _ hcob_aux
  refine ⟨HochschildCohomology.mkDeg (2 * i + 2 * j)
    (koszulMonomialCocycle K (2 * i) (2 * j) hj1) hcob, ?_⟩
  exact cohomologyToTargetCharNeTwo_mkDeg_eq_monomial h2 hj hcob
    (shuffleCoeff_koszulMonomialCocycle K hj1)

/-- When `(2 : K) ≠ 0`, `cohomologyToTargetCharNeTwo K h2` is surjective onto
`XuSnashallTargetCharNeTwo K`. -/
theorem cohomologyToTargetCharNeTwo_surjective {K : Type*} [CommRing K] [IsCancelMulZero K]
    (h2 : (2 : K) ≠ 0) : Function.Surjective (cohomologyToTargetCharNeTwo K h2) := by
  intro y
  have hy : y ∈ (cohomologyToTargetCharNeTwo K h2).toAlgHom.range := by
    have hspan := span_targetCharNeTwoMonomial_eq_top K
    have hsub : Submodule.span K
        (insert (1 : XuSnashallTargetCharNeTwo K)
          {z | ∃ (i j : ℕ) (hj : 1 ≤ j), z = targetCharNeTwoMonomial K i j hj}) ≤
        (cohomologyToTargetCharNeTwo K h2).toAlgHom.range.toSubmodule := by
      refine Submodule.span_le.mpr ?_
      rintro z (rfl | ⟨i, j, hj, rfl⟩)
      · exact ⟨1, map_one _⟩
      · exact targetCharNeTwoMonomial_mem_range_cohomologyToTargetCharNeTwo h2 i j hj
    rw [hspan] at hsub
    exact hsub trivial
  exact hy

end Papers.arxiv_2608_17706
