module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kremer, Nicolas Dupuis, "Efficient
   Classical Simulation of Heuristic Peaked Quantum Circuits", arXiv:2604.21908,
   https://arxiv.org/abs/2604.21908. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21908.Unswapping

import Mathlib.Tactic.FinCases

/-!
# Strict vs. Relaxed ("Equal") Acceptance Mode Separation (Appendix A.2)

This module formalizes the separation between strict-mode and relaxed ("equal")-mode unswapping
described in Appendix A.2 of Kremer and Dupuis,
*"Efficient Classical Simulation of Heuristic Peaked Quantum Circuits"* (`arXiv:2604.21908`,
Section A.2, lines 306–310):

- `czPairOp`, `czPairs4`: the 4-qubit diagonal entangling operator `CZ(0, 3) * CZ(1, 2)`.
- `strict_stuck_czPairs4`: `czPairs4` has exact bond dimensions `[2, 4, 2]` (total `8`) and is a
  strict local minimum where no single swap (`left`, `right`, or `both`) at any bond reduces the
  bond dimension, so `greedyUnswap 0 czPairs4` terminates without changing `czPairs4`.
- `relaxed_escapes_czPairs4`: under relaxed ("equal") acceptance, accepting a dimension-preserving
  `both` swap at bond `0` followed by a `both` swap at bond `1` reduces `czPairs4` to
  `CZ(0, 1) * CZ(2, 3)` with bond dimensions `[2, 1, 2]` (middle bond drops from `4` to `1`,
  total drops strictly from `8` to `5`).
-/

public section

namespace Papers.arxiv_2604_21908

open Cslib.Quantum Matrix Finset

/-- Controlled-`Z` unitary on qubit pair `(a, b)`. -/
@[expose] def czPairOp {N : ℕ} (a b : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x a && x b then -1 else 1

/-- The 4-qubit diagonal entangling operator `CZ(0, 3) * CZ(1, 2)` witnessing the strict-mode
local minimum vs. relaxed ("equal") mode escape of Appendix A.2. -/
@[expose] def czPairs4 : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ :=
  czPairOp 0 3 * czPairOp 1 2

private theorem czPairs4_apply (y x : Fin 4 → Bool) :
    czPairs4 y x =
      if y = x then (if x 0 && x 3 then -1 else 1) * (if x 1 && x 2 then -1 else 1) else 0 := by
  by_cases h : y = x
  · subst h; simp [czPairs4, czPairOp]
  · simp [czPairs4, czPairOp, h]

private def cut4_0 (A : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) :
    Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) ((Fin 3 → Bool) × (Fin 3 → Bool)) ℂ :=
  bipartiteMatricize (0 : Fin 3) A

private def cut4_1 (A : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) :
    Matrix ((Fin 2 → Bool) × (Fin 2 → Bool)) ((Fin 2 → Bool) × (Fin 2 → Bool)) ℂ :=
  bipartiteMatricize (1 : Fin 3) A

private def cut4_2 (A : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) :
    Matrix ((Fin 3 → Bool) × (Fin 3 → Bool)) ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ :=
  bipartiteMatricize (2 : Fin 3) A

private def join4_0 (a : Fin 1 → Bool) (b : Fin 3 → Bool) : Fin 4 → Bool
  | 0 => a 0
  | 1 => b 0
  | 2 => b 1
  | 3 => b 2

private def join4_1 (a : Fin 2 → Bool) (b : Fin 2 → Bool) : Fin 4 → Bool
  | 0 => a 0
  | 1 => a 1
  | 2 => b 0
  | 3 => b 1

private def join4_2 (a : Fin 3 → Bool) (b : Fin 1 → Bool) : Fin 4 → Bool
  | 0 => a 0
  | 1 => a 1
  | 2 => a 2
  | 3 => b 0

private theorem cut4_0_apply (A : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ)
    (pL : (Fin 1 → Bool) × (Fin 1 → Bool)) (pR : (Fin 3 → Bool) × (Fin 3 → Bool)) :
    cut4_0 A pL pR = A (join4_0 pL.1 pR.1) (join4_0 pL.2 pR.2) := by
  rw [cut4_0, bipartiteMatricize_apply]
  congr 1 <;> (funext q; fin_cases q <;> rfl)

private theorem cut4_1_apply (A : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ)
    (pL : (Fin 2 → Bool) × (Fin 2 → Bool)) (pR : (Fin 2 → Bool) × (Fin 2 → Bool)) :
    cut4_1 A pL pR = A (join4_1 pL.1 pR.1) (join4_1 pL.2 pR.2) := by
  rw [cut4_1, bipartiteMatricize_apply]
  congr 1 <;> (funext q; fin_cases q <;> rfl)

private theorem cut4_2_apply (A : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ)
    (pL : (Fin 3 → Bool) × (Fin 3 → Bool)) (pR : (Fin 1 → Bool) × (Fin 1 → Bool)) :
    cut4_2 A pL pR = A (join4_2 pL.1 pR.1) (join4_2 pL.2 pR.2) := by
  rw [cut4_2, bipartiteMatricize_apply]
  congr 1 <;> (funext q; fin_cases q <;> rfl)

private theorem join4_0_eq_iff (a1 a2 : Fin 1 → Bool) (b1 b2 : Fin 3 → Bool) :
    join4_0 a1 b1 = join4_0 a2 b2 ↔ a1 = a2 ∧ b1 = b2 := by
  constructor
  · intro h
    refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
    · fin_cases k; exact congrFun h 0
    · fin_cases k
      · exact congrFun h 1
      · exact congrFun h 2
      · exact congrFun h 3
  · rintro ⟨rfl, rfl⟩; rfl

private theorem join4_1_eq_iff (a1 a2 : Fin 2 → Bool) (b1 b2 : Fin 2 → Bool) :
    join4_1 a1 b1 = join4_1 a2 b2 ↔ a1 = a2 ∧ b1 = b2 := by
  constructor
  · intro h
    refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
    · fin_cases k
      · exact congrFun h 0
      · exact congrFun h 1
    · fin_cases k
      · exact congrFun h 2
      · exact congrFun h 3
  · rintro ⟨rfl, rfl⟩; rfl

private theorem join4_2_eq_iff (a1 a2 : Fin 3 → Bool) (b1 b2 : Fin 1 → Bool) :
    join4_2 a1 b1 = join4_2 a2 b2 ↔ a1 = a2 ∧ b1 = b2 := by
  constructor
  · intro h
    refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
    · fin_cases k
      · exact congrFun h 0
      · exact congrFun h 1
      · exact congrFun h 2
    · fin_cases k; exact congrFun h 3
  · rintro ⟨rfl, rfl⟩; rfl

private theorem rank_le_of_factor {α β γ : Type*} [Fintype β] [Fintype γ]
    (B : Matrix α β ℂ) (L : Matrix α γ ℂ) (R : Matrix γ β ℂ) (h : B = L * R) :
    B.rank ≤ Fintype.card γ := by
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)

private theorem rank_ge_of_diag_submatrix {α β : Type*} [Finite α] [Fintype β]
    (B : Matrix α β ℂ) (k : ℕ) (r : Fin k → α) (c : Fin k → β)
    (hdiag : ∀ a b : Fin k, a ≠ b → B (r a) (c b) = 0)
    (hnz : ∀ a : Fin k, B (r a) (c a) ≠ 0) :
    k ≤ B.rank := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let SL : Matrix (Fin k) α ℂ := Matrix.of fun a x ↦ if x = r a then (B (r a) (c a))⁻¹ else 0
  let SR : Matrix β (Fin k) ℂ := Matrix.of fun y b ↦ if y = c b then 1 else 0
  have hid : SL * B * SR = (1 : Matrix (Fin k) (Fin k) ℂ) := by
    ext a b
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, SL, SR, Matrix.of_apply, ite_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp [inv_mul_cancel₀ (hnz a)]
    · simp [hab, hdiag a b hab]
  calc
    k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = (1 : Matrix (Fin k) (Fin k) ℂ).rank := (Matrix.rank_one).symm
    _ = (SL * B * SR).rank := by rw [hid]
    _ ≤ (SL * B).rank := Matrix.rank_mul_le_left _ _
    _ ≤ B.rank := Matrix.rank_mul_le_right _ _

private theorem rank_ge_two_of_hadamard2 {α β : Type*} [Finite α] [Fintype β]
    (B : Matrix α β ℂ) (r0 r1 : α) (c0 c1 : β) (hrne : r0 ≠ r1)
    (h00 : B r0 c0 = 1) (h01 : B r0 c1 = 1) (h10 : B r1 c0 = 1) (h11 : B r1 c1 = -1) :
    2 ≤ B.rank := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let SL : Matrix (Fin 2) α ℂ := Matrix.of fun a x ↦
    if x = r0 then (1 / 2 : ℂ)
    else if x = r1 then (if a = 0 then 1 / 2 else -1 / 2) else 0
  let SR : Matrix β (Fin 2) ℂ := Matrix.of fun y b ↦
    if y = (if b = 0 then c0 else c1) then 1 else 0
  have hid : SL * B * SR = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, SL, SR, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : ∑ x : α, (if x = r0 then (1 / 2 : ℂ)
          else if x = r1 then (if a = 0 then 1 / 2 else -1 / 2) else 0) *
          B x (if b = 0 then c0 else c1) =
        (1 / 2 : ℂ) * B r0 (if b = 0 then c0 else c1) +
          (if a = 0 then (1 / 2 : ℂ) else -1 / 2) * B r1 (if b = 0 then c0 else c1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hrne.symm, Finset.mem_univ r1⟩)]
      have hzero : ∀ x ∈ (Finset.univ.erase r0).erase r1,
          (if x = r0 then (1 / 2 : ℂ)
            else if x = r1 then (if a = 0 then 1 / 2 else -1 / 2) else 0) *
            B x (if b = 0 then c0 else c1) = 0 := by
        intro x hx
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        simp [hx.1, hx.2.1]
      rw [Finset.sum_eq_zero hzero, add_zero]
      simp [hrne.symm]
    rw [h2]
    fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11] <;> norm_num
  calc
    2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
    _ = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := (Matrix.rank_one).symm
    _ = (SL * B * SR).rank := by rw [hid]
    _ ≤ (SL * B).rank := Matrix.rank_mul_le_left _ _
    _ ≤ B.rank := Matrix.rank_mul_le_right _ _

private theorem applySwapSide_both_diagonal {N : ℕ} (d : (Fin N → Bool) → ℂ) (i : Fin (N - 1)) :
    applySwapSide (Matrix.diagonal d) i .both =
      Matrix.diagonal (fun x ↦ d (x ∘ Equiv.swap (leftSite i) (rightSite i))) := by
  ext y x
  rw [applySwapSide_eq, permOp_mul_mul_permOp_apply]
  simp only [swapSideLeftPerm_both, swapSideRightPerm_both, Matrix.diagonal_apply, Equiv.symm_swap]
  have hiff : (y ∘ Equiv.swap (leftSite i) (rightSite i) =
      x ∘ Equiv.swap (leftSite i) (rightSite i)) ↔ y = x := by
    constructor
    · intro h
      funext q
      have := congrFun h (Equiv.swap (leftSite i) (rightSite i) q)
      simpa [Function.comp] using this
    · rintro rfl; rfl
  by_cases h : y = x
  · subst h; simp
  · have h1 : ¬(y ∘ Equiv.swap (leftSite i) (rightSite i) =
        x ∘ Equiv.swap (leftSite i) (rightSite i)) := fun hp ↦ h (hiff.mp hp)
    simp [h, h1]

private theorem opSchmidtRank_czPairs4 :
    opSchmidtRank czPairs4 0 = 2 ∧ opSchmidtRank czPairs4 1 = 4 ∧ opSchmidtRank czPairs4 2 = 2 := by
  have h0 : opSchmidtRank czPairs4 0 = 2 := by
    rw [opSchmidtRank_eq_rank]
    change (cut4_0 czPairs4).rank = 2
    apply le_antisymm
    · let L : Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) Bool ℂ :=
        Matrix.of fun pL b ↦ if pL.1 = pL.2 ∧ pL.1 0 = b then 1 else 0
      let R : Matrix Bool ((Fin 3 → Bool) × (Fin 3 → Bool)) ℂ :=
        Matrix.of fun b pR ↦
          if pR.1 = pR.2 then (if b && pR.1 2 then -1 else 1) * (if pR.1 0 && pR.1 1 then -1 else 1)
          else 0
      have hfac : cut4_0 czPairs4 = L * R := by
        ext pL pR
        simp only [cut4_0_apply, Matrix.of_apply, czPairs4_apply, Matrix.mul_apply, L, R]
        have hsum : ∑ b : Bool,
            (if pL.1 = pL.2 ∧ pL.1 0 = b then (1 : ℂ) else 0) *
              (if pR.1 = pR.2 then
                (if b && pR.1 2 then -1 else 1) * (if pR.1 0 && pR.1 1 then -1 else 1)
              else 0) =
            if pL.1 = pL.2 ∧ pR.1 = pR.2 then
              (if pL.1 0 && pR.1 2 then -1 else 1) * (if pR.1 0 && pR.1 1 then -1 else 1)
            else 0 := by
          by_cases h1 : pL.1 = pL.2 <;> by_cases h2 : pR.1 = pR.2
          · simp only [h1, h2, true_and, ↓reduceIte, ite_mul, one_mul, zero_mul]
            cases hb : pL.1 0 <;> simp
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        rw [hsum]
        simp only [join4_0_eq_iff]
        by_cases heq : pL.1 = pL.2 ∧ pR.1 = pR.2
        · rcases heq with ⟨h1, h2⟩
          simp [h1, h2, join4_0]
        · simp [heq]
      simpa using rank_le_of_factor (cut4_0 czPairs4) L R hfac
    · let f0 : Fin 1 → Bool := fun _ ↦ false
      let f1 : Fin 1 → Bool := fun _ ↦ true
      let g0 : Fin 3 → Bool := fun _ ↦ false
      let g1 : Fin 3 → Bool := fun k ↦ k = 2
      exact rank_ge_two_of_hadamard2 (cut4_0 czPairs4) (f0, f0) (f1, f1) (g0, g0) (g1, g1)
        (by intro h; have := congrFun (congrArg Prod.fst h) 0; simp [f0, f1] at this)
        (by simp [cut4_0_apply, czPairs4_apply, join4_0, f0, g0])
        (by simp [cut4_0_apply, czPairs4_apply, join4_0, f0, g1])
        (by simp [cut4_0_apply, czPairs4_apply, join4_0, f1, g0])
        (by simp [cut4_0_apply, czPairs4_apply, join4_0, f1, g1])
  have h1 : opSchmidtRank czPairs4 1 = 4 := by
    rw [opSchmidtRank_eq_rank]
    change (cut4_1 czPairs4).rank = 4
    apply le_antisymm
    · let L : Matrix ((Fin 2 → Bool) × (Fin 2 → Bool)) (Fin 2 → Bool) ℂ :=
        Matrix.of fun pL u ↦ if pL.1 = pL.2 ∧ pL.1 = u then 1 else 0
      let R : Matrix (Fin 2 → Bool) ((Fin 2 → Bool) × (Fin 2 → Bool)) ℂ :=
        Matrix.of fun u pR ↦
          if pR.1 = pR.2 then (if u 0 && pR.1 1 then -1 else 1) * (if u 1 && pR.1 0 then -1 else 1)
          else 0
      have hfac : cut4_1 czPairs4 = L * R := by
        ext pL pR
        simp only [cut4_1_apply, Matrix.of_apply, czPairs4_apply, Matrix.mul_apply, L, R]
        have hsum : ∑ u : Fin 2 → Bool,
            (if pL.1 = pL.2 ∧ pL.1 = u then (1 : ℂ) else 0) *
              (if pR.1 = pR.2 then
                (if u 0 && pR.1 1 then -1 else 1) * (if u 1 && pR.1 0 then -1 else 1)
              else 0) =
            if pL.1 = pL.2 ∧ pR.1 = pR.2 then
              (if pL.1 0 && pR.1 1 then -1 else 1) * (if pL.1 1 && pR.1 0 then -1 else 1)
            else 0 := by
          by_cases h1 : pL.1 = pL.2 <;> by_cases h2 : pR.1 = pR.2
          · simp only [h1, h2, true_and, ↓reduceIte, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq, Finset.mem_univ]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        rw [hsum]
        simp only [join4_1_eq_iff]
        by_cases heq : pL.1 = pL.2 ∧ pR.1 = pR.2
        · rcases heq with ⟨h1, h2⟩
          simp [h1, h2, join4_1]
        · simp [heq]
      simpa using rank_le_of_factor (cut4_1 czPairs4) L R hfac
    · let SL : Matrix (Fin 2 → Bool) ((Fin 2 → Bool) × (Fin 2 → Bool)) ℂ :=
        Matrix.of fun u pL ↦
          if pL.1 = pL.2 then
            (1 / 4 : ℂ) * (if u 1 && pL.1 0 then -1 else 1) * (if u 0 && pL.1 1 then -1 else 1)
          else 0
      let SR : Matrix ((Fin 2 → Bool) × (Fin 2 → Bool)) (Fin 2 → Bool) ℂ :=
        Matrix.of fun pR v ↦ if pR = (v, v) then 1 else 0
      have hid : SL * cut4_1 czPairs4 * SR = (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := by
        ext u v
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, SR, Matrix.of_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
        rw [Fintype.sum_prod_type]
        have hdiag : ∀ a : Fin 2 → Bool,
            ∑ b : Fin 2 → Bool, SL u (a, b) * cut4_1 czPairs4 (a, b) (v, v) =
            (1 / 4 : ℂ) * (if u 1 && a 0 then -1 else 1) * (if u 0 && a 1 then -1 else 1) *
              ((if a 0 && v 1 then -1 else 1) * (if a 1 && v 0 then -1 else 1)) := by
          intro a
          simp only [SL, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          congr 1
          have h0 : (cutBitEquiv (N := 4) 1).symm (a, v) 0 = a 0 := rfl
          have h1 : (cutBitEquiv (N := 4) 1).symm (a, v) 1 = a 1 := rfl
          have h2 : (cutBitEquiv (N := 4) 1).symm (a, v) 2 = v 0 := rfl
          have h3 : (cutBitEquiv (N := 4) 1).symm (a, v) 3 = v 1 := rfl
          simp only [cut4_1, bipartiteMatricize_apply, czPairs4_apply, ↓reduceIte, h0, h1, h2, h3]
          split_ifs <;> ring
        have hsum_eq :
            ∑ a : Fin 2 → Bool, ∑ b : Fin 2 → Bool,
              SL u (a, b) * cut4_1 czPairs4 (a, b) (v, v) =
            ∑ a : Fin 2 → Bool,
              (1 / 4 : ℂ) * (if u 1 && a 0 then -1 else 1) * (if u 0 && a 1 then -1 else 1) *
                ((if a 0 && v 1 then -1 else 1) * (if a 1 && v 0 then -1 else 1)) :=
          Finset.sum_congr rfl fun a _ ↦ hdiag a
        rw [hsum_eq]
        have hsplit : ∑ a : Fin 2 → Bool,
            (1 / 4 : ℂ) * (if u 1 && a 0 then -1 else 1) * (if u 0 && a 1 then -1 else 1) *
              ((if a 0 && v 1 then -1 else 1) * (if a 1 && v 0 then -1 else 1)) =
            (1 / 4 : ℂ) *
              (∑ b0 : Bool, (if u 1 && b0 then -1 else 1) * (if b0 && v 1 then -1 else 1)) *
              (∑ b1 : Bool, (if u 0 && b1 then -1 else 1) * (if b1 && v 0 then -1 else 1)) := by
          let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
            { toFun := fun f ↦ (f 0, f 1)
              invFun := fun p k ↦ if k = 0 then p.1 else p.2
              left_inv := fun f ↦ by funext k; fin_cases k <;> rfl
              right_inv := fun ⟨_, _⟩ ↦ rfl }
          refine (Fintype.sum_equiv e2 _ (fun p ↦
            (1 / 4 : ℂ) * (if u 1 && p.1 then -1 else 1) * (if u 0 && p.2 then -1 else 1) *
              ((if p.1 && v 1 then -1 else 1) * (if p.2 && v 0 then -1 else 1)))
            (fun _ ↦ rfl)).trans ?_
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_bool]
          ring
        rw [hsplit]
        have hu : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
          constructor
          · rintro rfl; exact ⟨rfl, rfl⟩
          · rintro ⟨h0, h1⟩; funext k; fin_cases k <;> assumption
        cases hu0 : u 0 <;> cases hu1 : u 1 <;> cases hv0 : v 0 <;> cases hv1 : v 1 <;>
          simp [hu, hu0, hu1, hv0, hv1] <;> norm_num
      calc
        4 = Fintype.card (Fin 2 → Bool) := by simp
        _ = (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).rank := (Matrix.rank_one).symm
        _ = (SL * cut4_1 czPairs4 * SR).rank := by rw [hid]
        _ ≤ (SL * cut4_1 czPairs4).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (cut4_1 czPairs4).rank := Matrix.rank_mul_le_right _ _
  have h2 : opSchmidtRank czPairs4 2 = 2 := by
    rw [opSchmidtRank_eq_rank]
    change (cut4_2 czPairs4).rank = 2
    apply le_antisymm
    · let L : Matrix ((Fin 3 → Bool) × (Fin 3 → Bool)) Bool ℂ :=
        Matrix.of fun pL b ↦
          if pL.1 = pL.2 ∧ pL.1 0 = b then (if pL.1 1 && pL.1 2 then -1 else 1) else 0
      let R : Matrix Bool ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ :=
        Matrix.of fun b pR ↦
          if pR.1 = pR.2 then (if b && pR.1 0 then -1 else 1) else 0
      have hfac : cut4_2 czPairs4 = L * R := by
        ext pL pR
        simp only [cut4_2_apply, Matrix.of_apply, czPairs4_apply, Matrix.mul_apply, L, R]
        have hsum : ∑ b : Bool,
            (if pL.1 = pL.2 ∧ pL.1 0 = b then (if pL.1 1 && pL.1 2 then (-1 : ℂ) else 1) else 0) *
              (if pR.1 = pR.2 then (if b && pR.1 0 then -1 else 1) else 0) =
            if pL.1 = pL.2 ∧ pR.1 = pR.2 then
              (if pL.1 0 && pR.1 0 then -1 else 1) * (if pL.1 1 && pL.1 2 then -1 else 1)
            else 0 := by
          by_cases h1 : pL.1 = pL.2 <;> by_cases h2 : pR.1 = pR.2
          · simp only [h1, h2, true_and, ↓reduceIte]
            cases hb : pL.2 0 <;> simp [mul_comm]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        rw [hsum]
        simp only [join4_2_eq_iff]
        by_cases heq : pL.1 = pL.2 ∧ pR.1 = pR.2
        · rcases heq with ⟨h1, h2⟩
          simp [h1, h2, join4_2]
        · simp [heq]
      simpa using rank_le_of_factor (cut4_2 czPairs4) L R hfac
    · let f0 : Fin 3 → Bool := fun _ ↦ false
      let f1 : Fin 3 → Bool := fun k ↦ k = 0
      let g0 : Fin 1 → Bool := fun _ ↦ false
      let g1 : Fin 1 → Bool := fun _ ↦ true
      exact rank_ge_two_of_hadamard2 (cut4_2 czPairs4) (f0, f0) (f1, f1) (g0, g0) (g1, g1)
        (by intro h; have := congrFun (congrArg Prod.fst h) 0; simp [f0, f1] at this)
        (by simp [cut4_2_apply, czPairs4_apply, join4_2, f0, g0])
        (by simp [cut4_2_apply, czPairs4_apply, join4_2, f0, g1])
        (by simp [cut4_2_apply, czPairs4_apply, join4_2, f1, g0])
        (by simp [cut4_2_apply, czPairs4_apply, join4_2, f1, g1])
  exact ⟨h0, h1, h2⟩

private theorem opSchmidtRank_swap_left_diag_ge {N : ℕ} (i : Fin (N - 1))
    (d : (Fin N → Bool) → ℂ) (hd : ∀ x, d x ≠ 0) :
    4 ≤ opSchmidtRank (applySwapSide (Matrix.diagonal d) i .left) i := by
  let r : Fin 4 → (Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool) := fun a ↦
    (fun q ↦ if q.val = i.val then decide (a.val / 2 = 1) else false,
     fun q ↦ if q.val = i.val then decide (a.val % 2 = 1) else false)
  let c : Fin 4 → (Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool) := fun b ↦
    (fun q ↦ if q.val = 0 then decide (b.val % 2 = 1) else false,
     fun q ↦ if q.val = 0 then decide (b.val / 2 = 1) else false)
  have hEntry : ∀ a b : Fin 4,
      bipartiteMatricize i (applySwapSide (Matrix.diagonal d) i .left) (r a) (c b) =
        if a = b then d ((cutBitEquiv i).symm ((r a).2, (c b).2)) else 0 := by
    intro a b
    simp only [bipartiteMatricize_apply, applySwapSide_eq, swapSideLeftPerm_left,
      swapSideRightPerm_left, permOp_matrix_one, Matrix.mul_one]
    have hcomp1 : (permOp (Equiv.swap (leftSite i) (rightSite i))).1 * Matrix.diagonal d =
        (permOp (Equiv.swap (leftSite i) (rightSite i))).1 * Matrix.diagonal d *
          (permOp (1 : Equiv.Perm (Fin N))).1 := by
      rw [permOp_matrix_one, Matrix.mul_one]
    have hval : ((permOp (Equiv.swap (leftSite i) (rightSite i))).1 * Matrix.diagonal d)
        ((cutBitEquiv i).symm ((r a).1, (c b).1)) ((cutBitEquiv i).symm ((r a).2, (c b).2)) =
        Matrix.diagonal d ((cutBitEquiv i).symm ((r a).1, (c b).1) ∘
          Equiv.swap (leftSite i) (rightSite i)) ((cutBitEquiv i).symm ((r a).2, (c b).2)) := by
      rw [hcomp1, permOp_mul_mul_permOp_apply]
      rfl
    rw [hval, Matrix.diagonal_apply]
    have hiff : ((cutBitEquiv i).symm ((r a).1, (c b).1) ∘
        Equiv.swap (leftSite i) (rightSite i) =
        (cutBitEquiv i).symm ((r a).2, (c b).2)) ↔ a = b := by
      constructor
      · intro h
        have hL := congrFun h (leftSite i)
        have hR := congrFun h (rightSite i)
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          cutBitEquiv_symm_apply, leftSite_val, rightSite_val, le_refl, ↓reduceDIte,
          show ¬(i.val + 1 ≤ i.val) by omega, r, c] at hL hR
        have h1 : b.val % 2 = a.val % 2 := by
          by_cases ha : a.val % 2 = 1 <;> by_cases hb : b.val % 2 = 1 <;> simp_all
        have h2 : a.val / 2 = b.val / 2 := by
          by_cases ha : a.val / 2 = 1 <;> by_cases hb : b.val / 2 = 1 <;> simp_all; omega
        exact Fin.ext (by omega)
      · rintro rfl
        funext q
        by_cases hqL : q = leftSite i
        · subst hqL
          simp [cutBitEquiv_symm_apply, leftSite_val, rightSite_val,
            show ¬(i.val + 1 ≤ i.val) by omega, r, c]
        · by_cases hqR : q = rightSite i
          · subst hqR
            simp [cutBitEquiv_symm_apply, leftSite_val, rightSite_val,
              show ¬(i.val + 1 ≤ i.val) by omega, r, c]
          · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hqL hqR,
              cutBitEquiv_symm_apply]
            by_cases hle : q.val ≤ i.val
            · have hne : q.val ≠ i.val := fun h ↦ hqL (Fin.ext h)
              simp [hle, hne, r]
            · have hne : q.val - (i.val + 1) ≠ 0 :=
                fun h ↦ hqR (Fin.ext (by rw [rightSite_val]; omega))
              simp [hle, hne, c]
    by_cases hab : a = b
    · subst hab
      have h1 := hiff.mpr rfl
      rw [h1]
      simp
    · have h1 : ¬((cutBitEquiv i).symm ((r a).1, (c b).1) ∘
          Equiv.swap (leftSite i) (rightSite i) =
          (cutBitEquiv i).symm ((r a).2, (c b).2)) := fun hp ↦ hab (hiff.mp hp)
      simp only [hab, h1, ↓reduceIte]
  rw [opSchmidtRank_eq_rank]
  exact rank_ge_of_diag_submatrix _ 4 r c
    (fun a b hab ↦ by rw [hEntry]; simp [hab])
    (fun a ↦ by rw [hEntry]; simp [hd])

private theorem opSchmidtRank_swap_right_diag_ge {N : ℕ} (i : Fin (N - 1))
    (d : (Fin N → Bool) → ℂ) (hd : ∀ x, d x ≠ 0) :
    4 ≤ opSchmidtRank (applySwapSide (Matrix.diagonal d) i .right) i := by
  let r : Fin 4 → (Fin (i.val + 1) → Bool) × (Fin (i.val + 1) → Bool) := fun a ↦
    (fun q ↦ if q.val = i.val then decide (a.val / 2 = 1) else false,
     fun q ↦ if q.val = i.val then decide (a.val % 2 = 1) else false)
  let c : Fin 4 → (Fin (N - i.val - 1) → Bool) × (Fin (N - i.val - 1) → Bool) := fun b ↦
    (fun q ↦ if q.val = 0 then decide (b.val % 2 = 1) else false,
     fun q ↦ if q.val = 0 then decide (b.val / 2 = 1) else false)
  have hEntry : ∀ a b : Fin 4,
      bipartiteMatricize i (applySwapSide (Matrix.diagonal d) i .right) (r a) (c b) =
        if a = b then d ((cutBitEquiv i).symm ((r a).1, (c b).1)) else 0 := by
    intro a b
    simp only [bipartiteMatricize_apply, applySwapSide_eq, swapSideLeftPerm_right,
      swapSideRightPerm_right, permOp_matrix_one, Matrix.one_mul]
    have hcomp1 : Matrix.diagonal d * (permOp (Equiv.swap (leftSite i) (rightSite i))).1 =
        (permOp (1 : Equiv.Perm (Fin N))).1 * Matrix.diagonal d *
          (permOp (Equiv.swap (leftSite i) (rightSite i))).1 := by
      rw [permOp_matrix_one, Matrix.one_mul]
    have hval : (Matrix.diagonal d * (permOp (Equiv.swap (leftSite i) (rightSite i))).1)
        ((cutBitEquiv i).symm ((r a).1, (c b).1)) ((cutBitEquiv i).symm ((r a).2, (c b).2)) =
        Matrix.diagonal d ((cutBitEquiv i).symm ((r a).1, (c b).1))
          ((cutBitEquiv i).symm ((r a).2, (c b).2) ∘ Equiv.swap (leftSite i) (rightSite i)) := by
      rw [hcomp1, permOp_mul_mul_permOp_apply]
      rfl
    rw [hval, Matrix.diagonal_apply]
    have hiff : ((cutBitEquiv i).symm ((r a).1, (c b).1) =
        (cutBitEquiv i).symm ((r a).2, (c b).2) ∘ Equiv.swap (leftSite i) (rightSite i)) ↔
        a = b := by
      constructor
      · intro h
        have hL := congrFun h (leftSite i)
        have hR := congrFun h (rightSite i)
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          cutBitEquiv_symm_apply, leftSite_val, rightSite_val, le_refl, ↓reduceDIte,
          show ¬(i.val + 1 ≤ i.val) by omega, r, c] at hL hR
        have h1 : a.val / 2 = b.val / 2 := by
          by_cases ha : a.val / 2 = 1 <;> by_cases hb : b.val / 2 = 1 <;> simp_all; omega
        have h2 : b.val % 2 = a.val % 2 := by
          by_cases ha : a.val % 2 = 1 <;> by_cases hb : b.val % 2 = 1 <;> simp_all
        exact Fin.ext (by omega)
      · rintro rfl
        funext q
        by_cases hqL : q = leftSite i
        · subst hqL
          simp [cutBitEquiv_symm_apply, leftSite_val, rightSite_val,
            show ¬(i.val + 1 ≤ i.val) by omega, r, c]
        · by_cases hqR : q = rightSite i
          · subst hqR
            simp [cutBitEquiv_symm_apply, leftSite_val, rightSite_val,
              show ¬(i.val + 1 ≤ i.val) by omega, r, c]
          · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hqL hqR,
              cutBitEquiv_symm_apply]
            by_cases hle : q.val ≤ i.val
            · have hne : q.val ≠ i.val := fun h ↦ hqL (Fin.ext h)
              simp [hle, hne, r]
            · have hne : q.val - (i.val + 1) ≠ 0 :=
                fun h ↦ hqR (Fin.ext (by rw [rightSite_val]; omega))
              simp [hle, hne, c]
    by_cases hab : a = b
    · subst hab
      have h1 := hiff.mpr rfl
      simp only [h1, ↓reduceIte]
    · have h1 : ¬((cutBitEquiv i).symm ((r a).1, (c b).1) =
          (cutBitEquiv i).symm ((r a).2, (c b).2) ∘
            Equiv.swap (leftSite i) (rightSite i)) := fun hp ↦ hab (hiff.mp hp)
      simp only [hab, h1, ↓reduceIte]
  rw [opSchmidtRank_eq_rank]
  exact rank_ge_of_diag_submatrix _ 4 r c
    (fun a b hab ↦ by rw [hEntry]; simp [hab])
    (fun a ↦ by rw [hEntry]; simp [hd])

private theorem czPairs4_eq_diagonal :
    czPairs4 = Matrix.diagonal fun x : Fin 4 → Bool ↦
      (if x 0 && x 3 then (-1 : ℂ) else 1) * (if x 1 && x 2 then -1 else 1) := by
  ext y x
  by_cases h : y = x
  · subst h; simp [czPairs4_apply]
  · simp [czPairs4_apply, h]

private theorem applySwapSide_both_czPairs4_0 :
    applySwapSide czPairs4 0 .both = czPairOp 1 3 * czPairOp 0 2 := by
  rw [czPairs4_eq_diagonal, applySwapSide_both_diagonal]
  simp only [czPairOp, Matrix.diagonal_mul_diagonal]
  congr 1

private theorem applySwapSide_both_czPairs4_1 :
    applySwapSide czPairs4 1 .both = czPairs4 := by
  rw [czPairs4_eq_diagonal, applySwapSide_both_diagonal]
  congr 1
  funext x
  have h0 : Equiv.swap (leftSite (N := 4) 1) (rightSite 1) 0 = 0 := by decide
  have h1 : Equiv.swap (leftSite (N := 4) 1) (rightSite 1) 1 = 2 := by decide
  have h2 : Equiv.swap (leftSite (N := 4) 1) (rightSite 1) 2 = 1 := by decide
  have h3 : Equiv.swap (leftSite (N := 4) 1) (rightSite 1) 3 = 3 := by decide
  simp only [Function.comp_apply, h0, h1, h2, h3, Bool.and_comm (x 2) (x 1)]

private theorem applySwapSide_both_czPairs4_2 :
    applySwapSide czPairs4 2 .both = czPairOp 0 2 * czPairOp 1 3 := by
  rw [czPairs4_eq_diagonal, applySwapSide_both_diagonal]
  simp only [czPairOp, Matrix.diagonal_mul_diagonal]
  congr 1

private theorem applySwapSide_both_step2_czPairs4 :
    applySwapSide (applySwapSide czPairs4 0 .both) 1 .both = czPairOp 0 1 * czPairOp 2 3 := by
  rw [applySwapSide_both_czPairs4_0]
  simp only [czPairOp, Matrix.diagonal_mul_diagonal]
  rw [applySwapSide_both_diagonal]
  congr 1
  funext x
  have h0 : Equiv.swap (leftSite (N := 4) 1) (rightSite 1) 0 = 0 := by decide
  have h1 : Equiv.swap (leftSite (N := 4) 1) (rightSite 1) 1 = 2 := by decide
  have h2 : Equiv.swap (leftSite (N := 4) 1) (rightSite 1) 2 = 1 := by decide
  have h3 : Equiv.swap (leftSite (N := 4) 1) (rightSite 1) 3 = 3 := by decide
  simp only [Function.comp_apply, h0, h1, h2, h3, mul_comm]

private theorem opSchmidtRank_cz02_cz13_ge_2 :
    2 ≤ opSchmidtRank (czPairOp (N := 4) 1 3 * czPairOp 0 2) 0 ∧
    2 ≤ opSchmidtRank (czPairOp (N := 4) 0 2 * czPairOp 1 3) 2 := by
  constructor
  · rw [opSchmidtRank_eq_rank]
    change 2 ≤ (cut4_0 (czPairOp (N := 4) 1 3 * czPairOp 0 2)).rank
    let f0 : Fin 1 → Bool := fun _ ↦ false
    let f1 : Fin 1 → Bool := fun _ ↦ true
    let g0 : Fin 3 → Bool := fun _ ↦ false
    let g1 : Fin 3 → Bool := fun k ↦ k = 1
    exact rank_ge_two_of_hadamard2 (cut4_0 (czPairOp (N := 4) 1 3 * czPairOp 0 2))
      (f0, f0) (f1, f1) (g0, g0) (g1, g1)
      (by intro h; have := congrFun (congrArg Prod.fst h) 0; simp [f0, f1] at this)
      (by simp [cut4_0_apply, czPairOp, join4_0, f0, g0])
      (by simp [cut4_0_apply, czPairOp, join4_0, f0, g1])
      (by simp [cut4_0_apply, czPairOp, join4_0, f1, g0])
      (by simp [cut4_0_apply, czPairOp, join4_0, f1, g1])
  · rw [opSchmidtRank_eq_rank]
    change 2 ≤ (cut4_2 (czPairOp (N := 4) 0 2 * czPairOp 1 3)).rank
    let f0 : Fin 3 → Bool := fun _ ↦ false
    let f1 : Fin 3 → Bool := fun k ↦ k = 1
    let g0 : Fin 1 → Bool := fun _ ↦ false
    let g1 : Fin 1 → Bool := fun _ ↦ true
    exact rank_ge_two_of_hadamard2 (cut4_2 (czPairOp (N := 4) 0 2 * czPairOp 1 3))
      (f0, f0) (f1, f1) (g0, g0) (g1, g1)
      (by intro h; have := congrFun (congrArg Prod.fst h) 1; simp [f0, f1] at this)
      (by simp [cut4_2_apply, czPairOp, join4_2, f0, g0])
      (by simp [cut4_2_apply, czPairOp, join4_2, f0, g1])
      (by simp [cut4_2_apply, czPairOp, join4_2, f1, g0])
      (by simp [cut4_2_apply, czPairOp, join4_2, f1, g1])

/-- **Appendix A.2 Strict Mode Local Minimum**: `czPairs4 = CZ(0, 3) * CZ(1, 2)` has exact bond
dimensions `[2, 4, 2]` (total `8`) and is completely stuck under strict-mode unswapping — no single
swap (`left`, `right`, or `both`) at any bond strictly reduces its bond dimension. -/
theorem strict_stuck_czPairs4 :
    totalEpsBondDim czPairs4 0 = 8 ∧
      (∀ j : Fin 3, ¬IsBondReducible czPairs4 0 j) ∧
      (greedyUnswap 0 czPairs4).op = czPairs4 := by
  rcases opSchmidtRank_czPairs4 with ⟨hr0, hr1, hr2⟩
  have htot : totalEpsBondDim czPairs4 0 = 8 := by
    rw [totalEpsBondDim_eq_sum]
    change ∑ j : Fin 3, epsBondDim czPairs4 0 j = 8
    simp only [epsBondDim_zero_eq_opSchmidtRank, Fin.sum_univ_three, hr0, hr1, hr2]
  let d4 : (Fin 4 → Bool) → ℂ := fun x ↦
    (if x 0 && x 3 then (-1 : ℂ) else 1) * (if x 1 && x 2 then -1 else 1)
  have hd4 : czPairs4 = Matrix.diagonal d4 := czPairs4_eq_diagonal
  have hd_nz : ∀ x : Fin 4 → Bool, d4 x ≠ 0 := by
    intro x
    dsimp only [d4]
    split_ifs <;> norm_num
  have hgeL : ∀ j : Fin 3, 4 ≤ opSchmidtRank (applySwapSide czPairs4 j .left) j := fun j ↦ by
    rw [hd4]
    exact opSchmidtRank_swap_left_diag_ge (N := 4) j d4 hd_nz
  have hgeR : ∀ j : Fin 3, 4 ≤ opSchmidtRank (applySwapSide czPairs4 j .right) j := fun j ↦ by
    rw [hd4]
    exact opSchmidtRank_swap_right_diag_ge (N := 4) j d4 hd_nz
  have hirr : ∀ j : Fin 3, ¬IsBondReducible czPairs4 0 j := by
    intro j
    rintro ⟨s, hs, hlt⟩
    rw [epsBondDim_zero_eq_opSchmidtRank, epsBondDim_zero_eq_opSchmidtRank] at hlt
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
      have := j.isLt
      rcases j with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hj with rfl | rfl | rfl
    · cases s with
      | none => exact hs rfl
      | left => have := hgeL 0; omega
      | right => have := hgeR 0; omega
      | both =>
        rw [applySwapSide_both_czPairs4_0] at hlt
        have := opSchmidtRank_cz02_cz13_ge_2.1
        omega
    · cases s with
      | none => exact hs rfl
      | left => have := hgeL 1; omega
      | right => have := hgeR 1; omega
      | both =>
        rw [applySwapSide_both_czPairs4_1] at hlt
        exact lt_irrefl _ hlt
    · cases s with
      | none => exact hs rfl
      | left => have := hgeL 2; omega
      | right => have := hgeR 2; omega
      | both =>
        rw [applySwapSide_both_czPairs4_2] at hlt
        have := opSchmidtRank_cz02_cz13_ge_2.2
        omega
  exact ⟨htot, hirr, greedyUnswap_eq_self_of_irreducible 0 czPairs4 hirr⟩

/-- **Appendix A.2 Relaxed ("Equal") Mode Escape**: accepting a dimension-preserving `both` swap
at bond `0` on `czPairs4`, followed by a `both` swap at bond `1`, yields `CZ(0, 1) * CZ(2, 3)`
whose middle bond dimension drops from `4` to `1` and whose total bond dimension drops strictly
from `8` to `5` (`5 < 8`). -/
theorem relaxed_escapes_czPairs4 :
    let m1 := applySwapSide czPairs4 0 .both
    let m2 := applySwapSide m1 1 .both
    epsBondDim m1 0 0 ≤ epsBondDim czPairs4 0 0 ∧
      epsBondDim m2 0 1 < epsBondDim m1 0 1 ∧
      epsBondDim m2 0 1 = 1 ∧
      totalEpsBondDim m2 0 = 5 ∧
      totalEpsBondDim m2 0 < totalEpsBondDim czPairs4 0 := by
  intro m1 m2
  rcases opSchmidtRank_czPairs4 with ⟨hr0, hr1, hr2⟩
  have hm1_0 : opSchmidtRank m1 0 ≤ 2 := by
    change opSchmidtRank (applySwapSide czPairs4 0 .both) 0 ≤ 2
    rw [applySwapSide_both_czPairs4_0, opSchmidtRank_eq_rank]
    change (cut4_0 (czPairOp (N := 4) 1 3 * czPairOp 0 2)).rank ≤ 2
    let L : Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) Bool ℂ :=
      Matrix.of fun pL b ↦ if pL.1 = pL.2 ∧ pL.1 0 = b then 1 else 0
    let R : Matrix Bool ((Fin 3 → Bool) × (Fin 3 → Bool)) ℂ :=
      Matrix.of fun b pR ↦
        if pR.1 = pR.2 then (if pR.1 0 && pR.1 2 then -1 else 1) * (if b && pR.1 1 then -1 else 1)
        else 0
    have hfac : cut4_0 (czPairOp (N := 4) 1 3 * czPairOp 0 2) = L * R := by
      ext pL pR
      simp only [cut4_0_apply, Matrix.of_apply, czPairOp, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply, Matrix.mul_apply, L, R]
      have hsum : ∑ b : Bool,
          (if pL.1 = pL.2 ∧ pL.1 0 = b then (1 : ℂ) else 0) *
            (if pR.1 = pR.2 then
              (if pR.1 0 && pR.1 2 then -1 else 1) * (if b && pR.1 1 then -1 else 1)
            else 0) =
          if pL.1 = pL.2 ∧ pR.1 = pR.2 then
            (if pR.1 0 && pR.1 2 then -1 else 1) * (if pL.1 0 && pR.1 1 then -1 else 1)
          else 0 := by
        by_cases h1 : pL.1 = pL.2 <;> by_cases h2 : pR.1 = pR.2
        · simp only [h1, h2, true_and, ↓reduceIte, ite_mul, one_mul, zero_mul]
          cases hb : pL.1 0 <;> simp
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hsum]
      simp only [join4_0_eq_iff]
      by_cases heq : pL.1 = pL.2 ∧ pR.1 = pR.2
      · rcases heq with ⟨h1, h2⟩
        simp [h1, h2, join4_0]
      · simp [heq]
    simpa using rank_le_of_factor _ L R hfac
  have hm1_0_eq : opSchmidtRank m1 0 = 2 := by
    have hge : 2 ≤ opSchmidtRank m1 0 := by
      change 2 ≤ opSchmidtRank (applySwapSide czPairs4 0 .both) 0
      rw [applySwapSide_both_czPairs4_0]
      exact opSchmidtRank_cz02_cz13_ge_2.1
    omega
  have hm1_1_eq : opSchmidtRank m1 1 = 4 := by
    rw [opSchmidtRank_applySwapSide_ne czPairs4 (by decide : (0 : Fin 3) ≠ 1) .both, hr1]
  have hm1_2_eq : opSchmidtRank m1 2 = 2 := by
    rw [opSchmidtRank_applySwapSide_ne czPairs4 (by decide : (0 : Fin 3) ≠ 2) .both, hr2]
  have hm2_0_eq : opSchmidtRank m2 0 = 2 := by
    rw [opSchmidtRank_applySwapSide_ne m1 (by decide : (1 : Fin 3) ≠ 0) .both, hm1_0_eq]
  have hm2_2_eq : opSchmidtRank m2 2 = 2 := by
    rw [opSchmidtRank_applySwapSide_ne m1 (by decide : (1 : Fin 3) ≠ 2) .both, hm1_2_eq]
  have hm2_1_eq : opSchmidtRank m2 1 = 1 := by
    have hm2_eq : m2 = czPairOp (N := 4) 0 1 * czPairOp 2 3 := applySwapSide_both_step2_czPairs4
    rw [hm2_eq, opSchmidtRank_eq_rank]
    change (cut4_1 (czPairOp (N := 4) 0 1 * czPairOp 2 3)).rank = 1
    apply le_antisymm
    · let L : Matrix ((Fin 2 → Bool) × (Fin 2 → Bool)) Unit ℂ :=
        Matrix.of fun pL _ ↦
          if pL.1 = pL.2 then (if pL.1 0 && pL.1 1 then -1 else 1) else 0
      let R : Matrix Unit ((Fin 2 → Bool) × (Fin 2 → Bool)) ℂ :=
        Matrix.of fun _ pR ↦
          if pR.1 = pR.2 then (if pR.1 0 && pR.1 1 then -1 else 1) else 0
      have hfac : cut4_1 (czPairOp (N := 4) 0 1 * czPairOp 2 3) = L * R := by
        ext pL pR
        simp only [cut4_1_apply, Matrix.of_apply, czPairOp, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply, Matrix.mul_apply, Fintype.sum_unique, L, R, join4_1_eq_iff]
        by_cases heq : pL.1 = pL.2 ∧ pR.1 = pR.2
        · rcases heq with ⟨h1, h2⟩
          simp [h1, h2, join4_1]
        · by_cases h1 : pL.1 = pL.2 <;> by_cases h2 : pR.1 = pR.2 <;> simp_all
      simpa using rank_le_of_factor _ L R hfac
    · exact rank_ge_of_diag_submatrix _ 1
        (fun _ ↦ (fun _ ↦ false, fun _ ↦ false))
        (fun _ ↦ (fun _ ↦ false, fun _ ↦ false))
        (fun a b hab ↦ False.elim (hab (Subsingleton.elim a b)))
        (fun _ ↦ by simp [cut4_1_apply, czPairOp, join4_1])
  have htot2 : totalEpsBondDim m2 0 = 5 := by
    rw [totalEpsBondDim_eq_sum]
    change ∑ j : Fin 3, epsBondDim m2 0 j = 5
    simp only [epsBondDim_zero_eq_opSchmidtRank, Fin.sum_univ_three,
      hm2_0_eq, hm2_1_eq, hm2_2_eq]
  have htot0 : totalEpsBondDim czPairs4 0 = 8 := strict_stuck_czPairs4.1
  refine ⟨?_, ?_, ?_, htot2, by omega⟩
  · rw [epsBondDim_zero_eq_opSchmidtRank, epsBondDim_zero_eq_opSchmidtRank, hm1_0_eq, hr0]
  · rw [epsBondDim_zero_eq_opSchmidtRank, epsBondDim_zero_eq_opSchmidtRank, hm2_1_eq, hm1_1_eq]
    omega
  · rw [epsBondDim_zero_eq_opSchmidtRank, hm2_1_eq]

end Papers.arxiv_2604_21908
