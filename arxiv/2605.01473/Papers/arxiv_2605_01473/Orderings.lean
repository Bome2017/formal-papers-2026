module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Haruto Konno, "A Unified
   Approach to Minimizing Symmetric Submodular Functions", arXiv:2605.01473,
   https://arxiv.org/abs/2605.01473. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01473.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordering Inequalities for Symmetric Submodular Functions

This module formalizes the core ordering theorems of Satoru Iwata and Haruto Konno,
*A Unified Approach to Minimizing Symmetric Submodular Functions* (`arXiv:2605.01473`),
Sections 2, 4, and 5:

- **Lemma 1**: `mcOrdering_cut_ineq` — the fundamental cut inequality
  for minimum capacity orderings of arbitrary submodular functions.
- **Theorem 4**: `isContractiblePair_of_isMCOrdering` — the last two
  elements of an MC-ordering of a symmetric submodular function form a contractible pair.
- **Lemma 2**: `isMCOrdering_alphaShift_of_isAlphaOrdering` — any
  `α`-ordering with respect to `f` is an MC-ordering with respect to `alphaShift α f`.
- **Theorem 5**: `alphaOrdering_cut_ineq` — the unified cut
  inequality `2 f(X) ≥ min_{x ∈ X} (1 + α) f({x}) + (1 - α) f({v_n})`.
- **Theorem 1** (`\label{thm:ma-order-cut}`, Queyranne): `isPendentPair_of_isMAOrdering`, recovered
  from `alphaOrdering_cut_ineq` at `α = -1`.
- **Theorem 2** (`\label{thm:md-order-cut}`, Nagamochi): `isFlatPair_of_isMDOrdering`, recovered
  from `alphaOrdering_cut_ineq` at `α = 1`.
- **Corollary 1**: `isContractiblePair_of_isAlphaOrdering` — for
  every `α ∈ [-1, 1]`, the last two elements of an `α`-ordering form a contractible pair.
-/

public section

open Finset

namespace Papers.arxiv_2605_01473

universe u

section MinimumCapacityOrdering

private theorem mcOrdering_cut_ineq_aux :
    ∀ (k : ℕ) {V : Type u} [Fintype V] [DecidableEq V] {f : Finset V → ℝ}
      (_ : TauCeti.IsSubmodular f) {v : Fin (k + 2) ≃ V} (_ : IsMCOrdering f v)
      {X : Finset V} (_ : X ⊂ Finset.univ)
      (hX : (X ∩ {v ⟨k, by omega⟩, v ⟨k + 1, by omega⟩}).card = 1),
      X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ f {x}) +
        f (prefixSet v (k + 1)) ≤ f X + f Xᶜ
  | 0, V, _, _, f, _, v, hv, X, _, hX => by
    have h01 : v 0 ≠ v 1 := v.injective.ne (by decide)
    have hsep := (card_inter_pair_eq_one_iff h01).mp hX
    have hpref1 : prefixSet v 1 = {v 0} := by
      have h := prefixSet_succ v 0
      simpa only [Fin.val_zero, prefixSet_zero, empty_union] using h
    have hall : ∀ x : V, x = v 0 ∨ x = v 1 := fun x ↦ by
      have hfin : (v.symm x).val = 0 ∨ (v.symm x).val = 1 := by omega
      rcases hfin with h | h
      · have h0 : v.symm x = 0 := Fin.ext h
        exact Or.inl (by rw [← h0, Equiv.apply_symm_apply])
      · have h1 : v.symm x = 1 := Fin.ext h
        exact Or.inr (by rw [← h1, Equiv.apply_symm_apply])
    by_cases h0X : v 0 ∈ X
    · have h1X : v 1 ∉ X := hsep.mp h0X
      have hXeq : X = {v 0} := by
        ext x
        simp only [mem_singleton]
        constructor
        · intro hx
          rcases hall x with rfl | rfl
          · rfl
          · exact absurd hx h1X
        · rintro rfl; exact h0X
      have hXceq : Xᶜ = {v 1} := by
        ext x
        simp only [mem_compl, hXeq, mem_singleton]
        constructor
        · intro hx
          rcases hall x with rfl | rfl
          · exact absurd rfl hx
          · rfl
        · rintro rfl; exact h01.symm
      have hmc : f {v 0} ≤ f {v 1} := by
        have h := isMCOrdering_iff.mp hv 0 1 (by decide)
        simpa only [Fin.val_zero, prefixSet_zero, empty_union] using h
      simp only [hpref1, hXceq]
      have hinf : X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ f {x}) = f {v 0} := by
        simp [hXeq]
      rw [hinf, hXeq]
      linarith
    · have h1X : v 1 ∈ X := by tauto
      have hXeq : X = {v 1} := by
        ext x
        simp only [mem_singleton]
        constructor
        · intro hx
          rcases hall x with rfl | rfl
          · exact absurd hx h0X
          · rfl
        · rintro rfl; exact h1X
      have hXceq : Xᶜ = {v 0} := by
        ext x
        simp only [mem_compl, hXeq, mem_singleton]
        constructor
        · intro hx
          rcases hall x with rfl | rfl
          · rfl
          · exact absurd rfl hx
        · rintro rfl; exact h01
      simp only [hpref1, hXceq]
      have hinf : X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ f {x}) = f {v 1} := by
        simp [hXeq]
      rw [hinf, hXeq]
  | k + 1, V, _, _, f, hf, v, hv, X, hXsub, hX => by
    have hnot0 : ∀ (Y : Finset V) (_ : Y ⊂ Finset.univ)
        (hY : (Y ∩ {v ⟨k + 1, by omega⟩, v ⟨k + 2, by omega⟩}).card = 1),
        v 0 ∉ Y →
        Y.inf' (nonempty_of_card_inter_pair_eq_one hY) (fun x ↦ f {x}) +
          f (prefixSet v (k + 2)) ≤ f Y + f Yᶜ := by
      intro Y _ hY hv0Y
      let V' := {x : V // x ≠ v 0}
      let lift : Finset V' → Finset V := fun S ↦ insert (v 0) (S.image Subtype.val)
      let f' : Finset V' → ℝ := fun S ↦ f (lift S) - f {v 0}
      have hf' : TauCeti.IsSubmodular f' := by
        rw [TauCeti.isSubmodular_def]
        intro A B
        have hunion : lift (A ∪ B) = lift A ∪ lift B := by
          ext x
          simp only [lift, mem_insert, mem_image, mem_union]
          constructor
          · rintro (rfl | ⟨y, hyA | hyB, rfl⟩)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr ⟨y, hyA, rfl⟩)
            · exact Or.inr (Or.inr ⟨y, hyB, rfl⟩)
          · rintro ((rfl | ⟨y, hyA, rfl⟩) | (rfl | ⟨y, hyB, rfl⟩))
            · exact Or.inl rfl
            · exact Or.inr ⟨y, Or.inl hyA, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨y, Or.inr hyB, rfl⟩
        have hinter : lift (A ∩ B) = lift A ∩ lift B := by
          ext x
          simp only [lift, mem_insert, mem_image, mem_inter]
          constructor
          · rintro (rfl | ⟨y, ⟨hyA, hyB⟩, rfl⟩)
            · exact ⟨Or.inl rfl, Or.inl rfl⟩
            · exact ⟨Or.inr ⟨y, hyA, rfl⟩, Or.inr ⟨y, hyB, rfl⟩⟩
          · rintro ⟨(rfl | ⟨y, hyA, rfl⟩), (h2 | ⟨z, hzB, hz⟩)⟩
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inl h2
            · have hyz : z = y := Subtype.ext hz
              exact Or.inr ⟨y, ⟨hyA, hyz ▸ hzB⟩, rfl⟩
        have hsub := hf.apply (lift A) (lift B)
        change f (lift (A ∪ B)) - f {v 0} + (f (lift (A ∩ B)) - f {v 0}) ≤
          f (lift A) - f {v 0} + (f (lift B) - f {v 0})
        rw [hunion, hinter]
        linarith
      let v' : Fin (k + 2) ≃ V' :=
        { toFun := fun i ↦ ⟨v i.succ, v.injective.ne (Fin.succ_ne_zero i)⟩
          invFun := fun y ↦ (v.symm y.val).pred (fun h ↦
            y.property (v.symm.injective (h.trans (v.symm_apply_apply 0).symm)))
          left_inv := fun i ↦ by
            simp only [Equiv.symm_apply_apply, Fin.pred_succ]
          right_inv := fun y ↦ by
            apply Subtype.ext
            simp only [Fin.succ_pred, Equiv.apply_symm_apply] }
      have hpref' : ∀ m : ℕ, m ≤ k + 2 → lift (prefixSet v' m) = prefixSet v (m + 1) := by
        intro m _
        ext x
        simp only [lift, mem_insert, mem_image, mem_prefixSet_iff]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · simp only [Equiv.symm_apply_apply, Fin.val_zero, Nat.succ_pos]
          · have hne0 : v.symm y.val ≠ 0 := fun h ↦
              y.property (v.symm.injective (h.trans (v.symm_apply_apply 0).symm))
            have hval : (v'.symm y).val = (v.symm y.val).val - 1 := by
              change ((v.symm y.val).pred hne0).val = _
              exact Fin.val_pred (v.symm y.val) hne0
            have hne0' : (v.symm y.val).val ≠ 0 := fun h0 ↦ hne0 (Fin.ext h0)
            omega
        · intro hx
          by_cases hxv0 : x = v 0
          · exact Or.inl hxv0
          · right
            refine ⟨⟨x, hxv0⟩, ?_, rfl⟩
            have hne0 : v.symm x ≠ 0 := fun h ↦
              hxv0 (v.symm.injective (h.trans (v.symm_apply_apply 0).symm))
            have hval : (v'.symm ⟨x, hxv0⟩).val = (v.symm x).val - 1 := by
              change ((v.symm x).pred hne0).val = _
              exact Fin.val_pred (v.symm x) hne0
            have hne0' : (v.symm x).val ≠ 0 := fun h0 ↦ hne0 (Fin.ext h0)
            omega
      have hv' : IsMCOrdering f' v' := by
        rw [isMCOrdering_iff]
        intro i j hij
        have hstep := isMCOrdering_iff.mp hv i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)
        have hlift_union : ∀ (S : Finset V') (a : V'),
            lift (S ∪ {a}) = lift S ∪ {a.val} := fun S a ↦ by
          ext x
          simp only [lift, mem_insert, mem_image, mem_union, mem_singleton]
          constructor
          · rintro (rfl | ⟨y, hy | rfl, rfl⟩)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr ⟨y, hy, rfl⟩)
            · exact Or.inr rfl
          · rintro ((rfl | ⟨y, hy, rfl⟩) | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨y, Or.inl hy, rfl⟩
            · exact Or.inr ⟨a, Or.inr rfl, rfl⟩
        have hli : lift (prefixSet v' i.val ∪ {v' i}) = prefixSet v i.succ.val ∪ {v i.succ} := by
          rw [hlift_union, hpref' i.val (by omega)]
          rfl
        have hlj : lift (prefixSet v' i.val ∪ {v' j}) = prefixSet v i.succ.val ∪ {v j.succ} := by
          rw [hlift_union, hpref' i.val (by omega)]
          rfl
        change f (lift (prefixSet v' i.val ∪ {v' i})) - f {v 0} ≤
          f (lift (prefixSet v' i.val ∪ {v' j})) - f {v 0}
        rw [hli, hlj]
        linarith
      let Y' : Finset V' := Finset.univ.filter (fun y : V' ↦ y.val ∈ Y)
      have hY'img : Y'.image Subtype.val = Y := by
        ext x
        simp only [Y', mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx
          exact ⟨⟨x, fun h ↦ hv0Y (h ▸ hx)⟩, hx, rfl⟩
      have hliftY' : lift Y' = insert (v 0) Y := by
        simp only [lift, hY'img]
      have hliftY'c : lift Y'ᶜ = Yᶜ := by
        ext x
        simp only [lift, mem_insert, mem_image, mem_compl, Y', mem_filter, mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact hv0Y
          · exact hy
        · intro hx
          by_cases hxv0 : x = v 0
          · exact Or.inl hxv0
          · exact Or.inr ⟨⟨x, hxv0⟩, hx, rfl⟩
      have hne' : v' ⟨k, by omega⟩ ≠ v' ⟨k + 1, by omega⟩ :=
        v'.injective.ne (by intro h; have := congrArg Fin.val h; simp at this)
      have hne : v ⟨k + 1, by omega⟩ ≠ v ⟨k + 2, by omega⟩ :=
        v.injective.ne (by intro h; have := congrArg Fin.val h; simp at this)
      have hY'card : (Y' ∩ {v' ⟨k, by omega⟩, v' ⟨k + 1, by omega⟩}).card = 1 := by
        rw [card_inter_pair_eq_one_iff hne']
        have hYsep := (card_inter_pair_eq_one_iff hne).mp hY
        simpa only [Y', mem_filter, mem_univ, true_and, v', Equiv.coe_fn_mk, Fin.succ_mk] using
          hYsep
      have hY'sub : Y' ⊂ Finset.univ := ssubset_univ_of_card_inter_pair_eq_one hne' hY'card
      have hih := mcOrdering_cut_ineq_aux k hf' hv' hY'sub hY'card
      obtain ⟨yStar, hyStarMem, hyStarEq⟩ :=
        Finset.exists_mem_eq_inf' (nonempty_of_card_inter_pair_eq_one hY'card) (fun y ↦ f' {y})
      rw [hyStarEq] at hih
      have hxStarMem : yStar.val ∈ Y := (Finset.mem_filter.mp hyStarMem).2
      have hliftStar : lift {yStar} = {v 0, yStar.val} := by
        ext x
        simp only [lift, image_singleton, mem_insert, mem_singleton]
      have hprefLast : lift (prefixSet v' (k + 1)) = prefixSet v (k + 2) :=
        hpref' (k + 1) (by omega)
      change (f (lift {yStar}) - f {v 0}) + (f (lift (prefixSet v' (k + 1))) - f {v 0}) ≤
        (f (lift Y') - f {v 0}) + (f (lift Y'ᶜ) - f {v 0}) at hih
      rw [hliftStar, hprefLast, hliftY', hliftY'c] at hih
      -- Submodularity on Y and {v 0, yStar.val}:
      have hsub := hf.apply Y {v 0, yStar.val}
      have hunionY : Y ⊔ {v 0, yStar.val} = insert (v 0) Y := by
        ext x
        simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro (hx | rfl | rfl)
          · exact Or.inr hx
          · exact Or.inl rfl
          · exact Or.inr hxStarMem
        · rintro (rfl | hx)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hx
      have hinterY : Y ⊓ {v 0, yStar.val} = {yStar.val} := by
        ext x
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · exact absurd hx hv0Y
          · rfl
        · rintro rfl
          exact ⟨hxStarMem, Or.inr rfl⟩
      rw [hunionY, hinterY] at hsub
      have hinfLe : Y.inf' (nonempty_of_card_inter_pair_eq_one hY) (fun x ↦ f {x}) ≤
          f {yStar.val} :=
        Finset.inf'_le (fun x ↦ f {x}) hxStarMem
      linarith
    by_cases hv0X : v 0 ∈ X
    · have hne : v ⟨k + 1, by omega⟩ ≠ v ⟨k + 2, by omega⟩ :=
        v.injective.ne (by intro h; have := congrArg Fin.val h; simp at this)
      have hXccard : (Xᶜ ∩ {v ⟨k + 1, by omega⟩, v ⟨k + 2, by omega⟩}).card = 1 :=
        card_compl_inter_pair_eq_one hne hX
      have hXcsub : Xᶜ ⊂ Finset.univ := ssubset_univ_of_card_inter_pair_eq_one hne hXccard
      have hv0Xc : v 0 ∉ Xᶜ := by simp [hv0X]
      have hstep := hnot0 Xᶜ hXcsub hXccard hv0Xc
      rw [compl_compl] at hstep
      have hle1 : f {v 0} ≤
          Xᶜ.inf' (nonempty_of_card_inter_pair_eq_one hXccard) (fun z ↦ f {z}) := by
        refine Finset.le_inf' _ _ fun z _ ↦ ?_
        have hmc := isMCOrdering_iff.mp hv 0 (v.symm z) (Fin.zero_le _)
        simpa only [Fin.val_zero, prefixSet_zero, empty_union, Equiv.apply_symm_apply] using hmc
      have hle2 : X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ f {x}) ≤ f {v 0} :=
        Finset.inf'_le (fun x ↦ f {x}) hv0X
      linarith
    · exact hnot0 X hXsub hX hv0X

/-- **Lemma 1** (`main.tex`, Section 4):
for a submodular function `f : Finset V → ℝ` on a finite set `V` of cardinality `n ≥ 2` and an
MC-ordering `v : Fin n ≃ V`, every subset `X ⊂ V` with `|X ∩ {v_{n-1}, v_n}| = 1` satisfies
`f(X) + f(V \ X) ≥ min_{x ∈ X} f({x}) + f(V_{n-1})`. -/
theorem mcOrdering_cut_ineq {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ} (hn : 2 ≤ n)
    {f : Finset V → ℝ} (hf : TauCeti.IsSubmodular f) {v : Fin n ≃ V} (hv : IsMCOrdering f v)
    {X : Finset V} (hXsub : X ⊂ Finset.univ)
    (hX : (X ∩ {v ⟨n - 2, by omega⟩, v ⟨n - 1, by omega⟩}).card = 1) :
    X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ f {x}) + f (prefixSet v (n - 1)) ≤
      f X + f Xᶜ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact mcOrdering_cut_ineq_aux k hf hv hXsub hX

/-- **Theorem 4** (`main.tex`, Section 4):
if `f : Finset V → ℝ` is symmetric submodular and `v : Fin n ≃ V` (`n ≥ 2`) is an MC-ordering of
`V` with respect to `f`, then `(v_{n-1}, v_n)` is a contractible pair. -/
theorem isContractiblePair_of_isMCOrdering {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}
    (hn : 2 ≤ n) {f : Finset V → ℝ} (hf : TauCeti.IsSymmSubmodular f) {v : Fin n ≃ V}
    (hv : IsMCOrdering f v) :
    IsContractiblePair f (v ⟨n - 2, by omega⟩) (v ⟨n - 1, by omega⟩) := by
  have hne : v ⟨n - 2, by omega⟩ ≠ v ⟨n - 1, by omega⟩ :=
    v.injective.ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
  rw [isContractiblePair_iff]
  refine ⟨hne, fun X hXsub hX ↦ ?_⟩
  have hineq := mcOrdering_cut_ineq hn hf.submodular hv hXsub hX
  rw [hf.symm X, prefixSet_pred_eq_compl_singleton v (by omega), hf.symm] at hineq
  have hminX : (Finset.univ : Finset V).inf' ⟨v ⟨n - 2, by omega⟩, mem_univ _⟩ (fun x ↦ f {x}) ≤
      X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ f {x}) :=
    Finset.le_inf' _ _ fun x _ ↦ Finset.inf'_le (fun y ↦ f {y}) (mem_univ x)
  have hminLast : (Finset.univ : Finset V).inf' ⟨v ⟨n - 2, by omega⟩, mem_univ _⟩ (fun x ↦ f {x}) ≤
      f {v ⟨n - 1, by omega⟩} :=
    Finset.inf'_le (fun y ↦ f {y}) (mem_univ _)
  linarith

end MinimumCapacityOrdering

section AlphaOrdering

/-- **Lemma 2** (`main.tex`, Section 5):
any `α`-ordering `v : Fin n ≃ V` with respect to `f` is an MC-ordering with respect to
`g(S) = f(S) + α ∑_{x ∈ S} f({x})`. -/
theorem isMCOrdering_alphaShift_of_isAlphaOrdering {V : Type u} [DecidableEq V] {n : ℕ}
    {α : ℝ} {f : Finset V → ℝ} {v : Fin n ≃ V} (hv : IsAlphaOrdering α f v) :
    IsMCOrdering (alphaShift α f) v :=
  isAlphaOrdering_iff_isMCOrdering_alphaShift.mp hv

/-- **Theorem 5** (`main.tex`, Section 5):
for a symmetric submodular function `f : Finset V → ℝ` and an `α`-ordering `v : Fin n ≃ V`
(`n ≥ 2`), every subset `X ⊂ V` with `|X ∩ {v_{n-1}, v_n}| = 1` satisfies
`2 f(X) ≥ min_{x ∈ X} (1 + α) f({x}) + (1 - α) f({v_n})`. -/
theorem alphaOrdering_cut_ineq {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} {f : Finset V → ℝ} (hf : TauCeti.IsSymmSubmodular f) {v : Fin n ≃ V}
    (hv : IsAlphaOrdering α f v) {X : Finset V} (hXsub : X ⊂ Finset.univ)
    (hX : (X ∩ {v ⟨n - 2, by omega⟩, v ⟨n - 1, by omega⟩}).card = 1) :
    X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ (1 + α) * f {x}) +
      (1 - α) * f {v ⟨n - 1, by omega⟩} ≤ 2 * f X := by
  have hgSub : TauCeti.IsSubmodular (alphaShift α f) := isSubmodular_alphaShift hf.submodular α
  have hgMC : IsMCOrdering (alphaShift α f) v := isMCOrdering_alphaShift_of_isAlphaOrdering hv
  have hineq := mcOrdering_cut_ineq hn hgSub hgMC hXsub hX
  -- Expand g(X) + g(Xᶜ):
  have hsumCompl : ∑ x ∈ X, f {x} + ∑ x ∈ Xᶜ, f {x} = ∑ x : V, f {x} := by
    rw [← Finset.sum_union disjoint_compl_right, union_compl]
  have hLHS : alphaShift α f X + alphaShift α f Xᶜ =
      2 * f X + α * ∑ x : V, f {x} := by
    simp only [alphaShift_apply, hf.symm X]
    rw [← hsumCompl]
    ring
  have hprefEq : prefixSet v (n - 1) = {v ⟨n - 1, by omega⟩}ᶜ :=
    prefixSet_pred_eq_compl_singleton v (by omega)
  have hsumPref : ∑ x ∈ prefixSet v (n - 1), f {x} + f {v ⟨n - 1, by omega⟩} = ∑ x : V, f {x} := by
    rw [hprefEq, ← Finset.sum_singleton (fun x : V ↦ f {x}) (v ⟨n - 1, by omega⟩),
      ← Finset.sum_union disjoint_compl_left, Finset.union_comm, union_compl]
  have hgPref : alphaShift α f (prefixSet v (n - 1)) =
      f {v ⟨n - 1, by omega⟩} + α * (∑ x : V, f {x} - f {v ⟨n - 1, by omega⟩}) := by
    rw [alphaShift_apply, hprefEq, hf.symm, ← hprefEq, ← hsumPref]
    ring
  have hinfEq : X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ alphaShift α f {x}) =
      X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ (1 + α) * f {x}) := by
    refine le_antisymm
      (Finset.le_inf' _ _ fun x hx ↦ ?_) (Finset.le_inf' _ _ fun x hx ↦ ?_)
    · rw [← alphaShift_singleton α f x]
      exact Finset.inf'_le (fun y ↦ alphaShift α f {y}) hx
    · rw [alphaShift_singleton α f x]
      exact Finset.inf'_le (fun y ↦ (1 + α) * f {y}) hx
  rw [hLHS, hgPref, hinfEq] at hineq
  linarith

/-- **Theorem 1** (Queyranne 1998; `main.tex`, Section 2):
if `f : Finset V → ℝ` is symmetric submodular and `v : Fin n ≃ V` (`n ≥ 2`) is an MA-ordering of
`V` with respect to `f`, then `(v_{n-1}, v_n)` is a pendent pair. Recovered from
`alphaOrdering_cut_ineq` at `α = -1`. -/
theorem isPendentPair_of_isMAOrdering {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}
    (hn : 2 ≤ n) {f : Finset V → ℝ} (hf : TauCeti.IsSymmSubmodular f) {v : Fin n ≃ V}
    (hv : IsMAOrdering f v) :
    IsPendentPair f (v ⟨n - 2, by omega⟩) (v ⟨n - 1, by omega⟩) := by
  have hne : v ⟨n - 2, by omega⟩ ≠ v ⟨n - 1, by omega⟩ :=
    v.injective.ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
  rw [isPendentPair_iff]
  refine ⟨hne, fun X hXsub hX ↦ ?_⟩
  have hineq := alphaOrdering_cut_ineq hn hf (isAlphaOrdering_neg_one_iff.mpr hv) hXsub hX
  have hinfZero : X.inf' (nonempty_of_card_inter_pair_eq_one hX)
      (fun x ↦ (1 + (-1 : ℝ)) * f {x}) = 0 := by
    have hconst : X.inf' (nonempty_of_card_inter_pair_eq_one hX)
        (fun x ↦ (1 + (-1 : ℝ)) * f {x}) =
        X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun _ ↦ (0 : ℝ)) := by
      refine le_antisymm
        (Finset.le_inf' _ _ fun x hx ↦ ?_) (Finset.le_inf' _ _ fun x hx ↦ ?_)
      · have h0 : (1 + (-1 : ℝ)) * f {x} = 0 := by ring
        rw [← h0]
        exact Finset.inf'_le (fun y ↦ (1 + (-1 : ℝ)) * f {y}) hx
      · have h0 : (1 + (-1 : ℝ)) * f {x} = 0 := by ring
        rw [h0]
        exact Finset.inf'_le (fun _ ↦ (0 : ℝ)) hx
    rw [hconst]
    exact Finset.inf'_const (nonempty_of_card_inter_pair_eq_one hX) (0 : ℝ)
  rw [hinfZero] at hineq
  linarith

/-- **Theorem 2** (Nagamochi 2010; `main.tex`, Section 2):
if `f : Finset V → ℝ` is symmetric submodular and `v : Fin n ≃ V` (`n ≥ 2`) is an MD-ordering of
`V` with respect to `f`, then `(v_{n-1}, v_n)` is a flat pair. Recovered from
`alphaOrdering_cut_ineq` at `α = 1`. -/
theorem isFlatPair_of_isMDOrdering {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}
    (hn : 2 ≤ n) {f : Finset V → ℝ} (hf : TauCeti.IsSymmSubmodular f) {v : Fin n ≃ V}
    (hv : IsMDOrdering f v) :
    IsFlatPair f (v ⟨n - 2, by omega⟩) (v ⟨n - 1, by omega⟩) := by
  have hne : v ⟨n - 2, by omega⟩ ≠ v ⟨n - 1, by omega⟩ :=
    v.injective.ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
  rw [isFlatPair_iff]
  refine ⟨hne, fun X hXsub hX ↦ ?_⟩
  have hineq := alphaOrdering_cut_ineq hn hf (isAlphaOrdering_one_iff.mpr hv) hXsub hX
  have hinfTwo : 2 * X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ f {x}) ≤
      X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ (1 + (1 : ℝ)) * f {x}) := by
    refine Finset.le_inf' _ _ fun x hx ↦ ?_
    have hle := Finset.inf'_le (fun y ↦ f {y}) hx
    linarith
  linarith

/-- **Corollary 1** (`main.tex`, Section 5):
if `f : Finset V → ℝ` is symmetric submodular, `v : Fin n ≃ V` (`n ≥ 2`) is an `α`-ordering of `V`
with respect to `f`, and `α ∈ [-1, 1]`, then `(v_{n-1}, v_n)` is a contractible pair. -/
theorem isContractiblePair_of_isAlphaOrdering {V : Type u} [Fintype V] [DecidableEq V] {n : ℕ}
    (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Icc (-1 : ℝ) 1) {f : Finset V → ℝ}
    (hf : TauCeti.IsSymmSubmodular f) {v : Fin n ≃ V} (hv : IsAlphaOrdering α f v) :
    IsContractiblePair f (v ⟨n - 2, by omega⟩) (v ⟨n - 1, by omega⟩) := by
  have hne : v ⟨n - 2, by omega⟩ ≠ v ⟨n - 1, by omega⟩ :=
    v.injective.ne (by intro h; have := congrArg Fin.val h; simp at this; omega)
  have h1p : 0 ≤ 1 + α := by linarith [hα.1]
  have h1m : 0 ≤ 1 - α := by linarith [hα.2]
  rw [isContractiblePair_iff]
  refine ⟨hne, fun X hXsub hX ↦ ?_⟩
  have hineq := alphaOrdering_cut_ineq hn hf hv hXsub hX
  set m := (Finset.univ : Finset V).inf' ⟨v ⟨n - 2, by omega⟩, mem_univ _⟩ (fun x ↦ f {x})
  have hinfX : (1 + α) * m ≤
      X.inf' (nonempty_of_card_inter_pair_eq_one hX) (fun x ↦ (1 + α) * f {x}) := by
    refine Finset.le_inf' _ _ fun x _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le (fun y ↦ f {y}) (mem_univ x)) h1p
  have hlast : (1 - α) * m ≤ (1 - α) * f {v ⟨n - 1, by omega⟩} :=
    mul_le_mul_of_nonneg_left (Finset.inf'_le (fun y ↦ f {y}) (mem_univ _)) h1m
  linarith

end AlphaOrdering

end Papers.arxiv_2605_01473
