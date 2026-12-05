module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.SKPieceAssembly
public import Papers.arxiv_2610_37630.SKPathTablesAlg

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step-Counted Colorful SK Polynomial Assembly and Cost Analysis

Formalization under standard Lean axioms of the step-counted `RealAlg` polynomial-array arithmetic,
piece-polynomial assembly $\Psi_A$, truncated exponential $E_A$, direct-edge updates $F_A$,
accepting-coefficient extraction $f_A^\chi(k, S)$, and deterministic operation-count bound
Proposition 4.4 (`\label{prop:sk-colorful}`, `\eqref{eq:sk-colorful-cost}`) in Section 4.3 of
Qiang Wu, *"Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields via Cluster
Expansion"* (`arXiv:2610.37630v1`).

## Main declarations

- `Papers.arxiv_2610_37630.skArrayAddAlg`, `Papers.arxiv_2610_37630.skArraySmulAlg`,
  `Papers.arxiv_2610_37630.skArrayMulAlg`, `Papers.arxiv_2610_37630.get_skArrayMulAlg_eval`,
  `Papers.arxiv_2610_37630.skArrayMulAlg_ops_le`.
- `Papers.arxiv_2610_37630.skPiecePolyFromTablesAlg`,
  `Papers.arxiv_2610_37630.skExpPolyFromPieceAlg`,
  `Papers.arxiv_2610_37630.skAssembledPolyFromTablesAlg`,
  `Papers.arxiv_2610_37630.skAcceptingSumAlg`.
- `Papers.arxiv_2610_37630.skColorfulFromTablesCostConst`,
  `Papers.arxiv_2610_37630.skColorfulFromTablesAlg`,
  `Papers.arxiv_2610_37630.get_skColorfulFromTablesAlg_eval`,
  `Papers.arxiv_2610_37630.skColorfulFromTablesAlg_ops_le`.
- `Papers.arxiv_2610_37630.skColorfulCostConst`,
  `Papers.arxiv_2610_37630.skColorfulCostConst_pos`,
  `Papers.arxiv_2610_37630.skColorfulAlg`,
  `Papers.arxiv_2610_37630.get_skColorfulAlg_eval`,
  `Papers.arxiv_2610_37630.skColorfulAlg_ops_le`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`), Section 4.3
  (`\label{subsec:sk-colorful}`, `\eqref{eq:sk-piece-polynomial}`–`\eqref{eq:sk-array-size}`,
  `\eqref{eq:sk-colorful-cost}`, L1063–1197) and Algorithm 2
  (`\label{alg:sk-sum}`, L1235–1243).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset
open scoped BigOperators

section PolynomialArrayAlgorithms

private lemma buildTable_ops_le_of_bound {ι κ : Type*} [Fintype κ] (f : κ → RealAlg ι ℝ)
    (B : ℕ) (env : ι → ℝ) (hB : ∀ k : κ, (f k).ops env ≤ B) :
    (buildTable f).ops env ≤ 1 + Fintype.card κ * (B + 1) := by
  have hbt := ops_buildTable_le f env
  have hsum : ∑ k : κ, (f k).ops env ≤ Fintype.card κ * B :=
    (Finset.sum_le_sum fun k _ ↦ hB k).trans (by simp)
  linarith

private lemma sumFinsetAlg_univ_ops_le {ι α : Type*} [Fintype α] (f : α → RealAlg ι ℝ)
    (B : ℕ) (env : ι → ℝ) (hB : ∀ x : α, (f x).ops env ≤ B) :
    (sumFinsetAlg (Finset.univ : Finset α) f).ops env ≤ 1 + Fintype.card α * (B + 2) := by
  have hs := sumFinsetAlg_ops_le (Finset.univ : Finset α) f env
  have hsum : ∑ x : α, (f x).ops env ≤ Fintype.card α * B :=
    (Finset.sum_le_sum fun x _ ↦ hB x).trans (by simp)
  rw [Finset.card_univ] at hs; linarith

private lemma six_le_card_skArrayIdx (N : ℕ) (A : Finset (Fin N)) (L : ℕ) :
    6 ≤ Fintype.card (SKArrayIdx N A L) := by
  rw [card_skArrayIdx]
  have h6 : 6 ≤ 6 ^ (A.card + 1) :=
    pow_succ' 6 A.card ▸ Nat.le_mul_of_pos_right 6 (Nat.pow_pos (by norm_num))
  calc 6 = 1 * 1 * 6 := by ring
    _ ≤ (L + 1) * 2 ^ (2 * L) * 6 ^ (A.card + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_pos L) (Nat.one_le_pow _ 2 (by norm_num))) h6

private lemma card_skArrayIdx_le (N : ℕ) (A : Finset (Fin N)) (L : ℕ) :
    Fintype.card (SKArrayIdx N A L) ≤ 6 * (N + 2 * L + 1) * 16 ^ L * 36 ^ A.card := by
  rw [card_skArrayIdx]
  have h4 : 2 ^ (2 * L) ≤ 16 ^ L := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) L
  have h6 : 6 ^ (A.card + 1) ≤ 6 * 36 ^ A.card :=
    pow_succ' 6 A.card ▸ Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by norm_num) A.card)
  calc (L + 1) * 2 ^ (2 * L) * 6 ^ (A.card + 1)
      ≤ (N + 2 * L + 1) * 16 ^ L * (6 * 36 ^ A.card) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) h4) h6
    _ = 6 * (N + 2 * L + 1) * 16 ^ L * 36 ^ A.card := by ring

private lemma card_skArrayIdx_le_cube (N : ℕ) (A : Finset (Fin N)) (L : ℕ) :
    Fintype.card (SKArrayIdx N A L) ≤ 6 * (N + 2 * L + 1) ^ 3 * 16 ^ L * 36 ^ A.card :=
  (card_skArrayIdx_le N A L).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 6 (Nat.le_self_pow (by norm_num) _))))

private lemma card_skArrayIdx_sq_le (N : ℕ) (A : Finset (Fin N)) (L : ℕ) :
    Fintype.card (SKArrayIdx N A L) * Fintype.card (SKArrayIdx N A L) ≤
      36 * (N + 2 * L + 1) ^ 2 * 16 ^ L * 36 ^ A.card := by
  rw [card_skArrayIdx]
  have h2 : 2 ^ (2 * L) = 4 ^ L := by rw [pow_mul]; norm_num
  have h6 : 6 ^ (A.card + 1) = 6 * 6 ^ A.card := pow_succ' 6 A.card
  have h4sq : 4 ^ L * 4 ^ L = 16 ^ L := by rw [← mul_pow]; norm_num
  have h6sq : 6 ^ A.card * 6 ^ A.card = 36 ^ A.card := by rw [← mul_pow]; norm_num
  have hLsq : (L + 1) * (L + 1) ≤ (N + 2 * L + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  calc ((L + 1) * 2 ^ (2 * L) * 6 ^ (A.card + 1)) * ((L + 1) * 2 ^ (2 * L) * 6 ^ (A.card + 1))
      = 36 * ((L + 1) * (L + 1)) * (4 ^ L * 4 ^ L) * (6 ^ A.card * 6 ^ A.card) := by
        rw [h2, h6]; ring
    _ = 36 * ((L + 1) * (L + 1)) * 16 ^ L * 36 ^ A.card := by rw [h4sq, h6sq]
    _ ≤ 36 * (N + 2 * L + 1) ^ 2 * 16 ^ L * 36 ^ A.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 hLsq))

private noncomputable def skArrayOneAlg {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ} :
    RealAlg ι (MemoTable (SKArrayIdx N A L)) :=
  buildTable fun idx ↦ if idx = (0, ∅, fun _ ↦ 0) then RealAlg.one else RealAlg.zero

private lemma get_skArrayOneAlg_eval {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (env : ι → ℝ) (idx : SKArrayIdx N A L) :
    ((skArrayOneAlg : RealAlg ι (MemoTable (SKArrayIdx N A L))).eval env).get idx =
      skArrayOne idx := by
  unfold skArrayOneAlg; rw [get_buildTable_eval, skArrayOne_apply]; split_ifs <;> simp

private lemma skArrayOneAlg_ops_le {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (env : ι → ℝ) :
    (skArrayOneAlg : RealAlg ι (MemoTable (SKArrayIdx N A L))).ops env ≤
      3 * Fintype.card (SKArrayIdx N A L) := by
  unfold skArrayOneAlg
  have hbt := buildTable_ops_le_of_bound (ι := ι)
    (fun idx : SKArrayIdx N A L ↦ if idx = (0, ∅, fun _ ↦ 0) then RealAlg.one else RealAlg.zero)
    1 env fun idx ↦ by split_ifs <;> simp
  have := six_le_card_skArrayIdx N A L; omega

/-- Pointwise addition of two memoized polynomial coefficient arrays. -/
noncomputable def skArrayAddAlg {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (F G : MemoTable (SKArrayIdx N A L)) : RealAlg ι (MemoTable (SKArrayIdx N A L)) :=
  buildTable fun idx ↦ addAlg (readTable F idx) (readTable G idx)
/-- Exactness of `skArrayAddAlg`: every entry equals `skArrayAdd F.get G.get idx`. -/
theorem get_skArrayAddAlg_eval {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (F G : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ) (idx : SKArrayIdx N A L) :
    ((skArrayAddAlg F G : RealAlg ι _).eval env).get idx = skArrayAdd F.get G.get idx := by
  unfold skArrayAddAlg; simp [skArrayAdd_apply]
/-- Operation-count bound `5 * K_{b,L}` for `skArrayAddAlg`. -/
theorem skArrayAddAlg_ops_le {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (F G : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ) :
    (skArrayAddAlg F G : RealAlg ι _).ops env ≤ 5 * Fintype.card (SKArrayIdx N A L) := by
  unfold skArrayAddAlg
  have hbt := buildTable_ops_le_of_bound
    (fun idx ↦ addAlg (readTable F idx) (readTable G idx)) 3 env fun idx ↦ by simp
  have := six_le_card_skArrayIdx N A L; omega

/-- Scalar multiplication of a memoized polynomial coefficient array by a step-counted scalar `c`
(memoized once before scaling all entries). -/
noncomputable def skArraySmulAlg {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (c : RealAlg ι ℝ) (F : MemoTable (SKArrayIdx N A L)) :
    RealAlg ι (MemoTable (SKArrayIdx N A L)) :=
  (memoVal c).seqBind fun cReg ↦
    buildTable fun idx ↦ mulAlg (readVal cReg) (readTable F idx)
/-- Exactness of `skArraySmulAlg`: every entry equals `skArraySmul (c.eval env) F.get idx`. -/
theorem get_skArraySmulAlg_eval {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (c : RealAlg ι ℝ) (F : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ)
    (idx : SKArrayIdx N A L) :
    ((skArraySmulAlg c F : RealAlg ι _).eval env).get idx =
      skArraySmul (c.eval env) F.get idx := by
  unfold skArraySmulAlg; simp [skArraySmul_apply]
/-- Operation-count bound `c.ops env + 6 * K_{b,L}` for `skArraySmulAlg`. -/
theorem skArraySmulAlg_ops_le {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (c : RealAlg ι ℝ) (F : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ) :
    (skArraySmulAlg c F : RealAlg ι _).ops env ≤
      c.ops env + 6 * Fintype.card (SKArrayIdx N A L) := by
  unfold skArraySmulAlg; rw [RealAlg.seqBind_ops, memoVal_ops]
  have hbt := buildTable_ops_le_of_bound
    (fun idx ↦ mulAlg (readVal ((memoVal c).eval env)) (readTable F idx)) 3 env
    fun idx ↦ by simp
  have := six_le_card_skArrayIdx N A L; omega

private noncomputable def skScatterListAlg {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (F G : MemoTable (SKArrayIdx N A L)) :
    List (SKArrayIdx N A L × SKArrayIdx N A L) → MemoTable (SKArrayIdx N A L) →
      RealAlg ι (MemoTable (SKArrayIdx N A L))
  | [], T => RealAlg.ret T
  | p :: ps, T =>
    (RealAlg.tick (2 * L + A.card + 3)).andThen <|
      (if h : p.1.1.1 + p.2.1.1 ≤ L ∧ Disjoint p.1.2.1 p.2.2.1 then
        let idx : SKArrayIdx N A L :=
          (⟨p.1.1.1 + p.2.1.1, Nat.lt_succ_of_le h.1⟩, p.1.2.1 ∪ p.2.2.1,
            degVecAdd p.1.2.2 p.2.2.2)
        writeTable T idx (addAlg (readTable T idx) (mulAlg (readTable F p.1) (readTable G p.2)))
      else RealAlg.ret T).seqBind fun T' ↦ skScatterListAlg F G ps T'

private lemma get_skScatterListAlg_eval {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (F G : MemoTable (SKArrayIdx N A L)) (ps : List (SKArrayIdx N A L × SKArrayIdx N A L))
    (T : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ) (idx : SKArrayIdx N A L) :
    ((skScatterListAlg F G ps T : RealAlg ι _).eval env).get idx = T.get idx +
      (ps.map fun p ↦
        if h : p.1.1.1 + p.2.1.1 ≤ L ∧ Disjoint p.1.2.1 p.2.2.1 then
          skArraySingle (⟨p.1.1.1 + p.2.1.1, Nat.lt_succ_of_le h.1⟩, p.1.2.1 ∪ p.2.2.1,
            degVecAdd p.1.2.2 p.2.2.2) (F.get p.1 * G.get p.2) idx
        else 0).sum := by
  induction ps generalizing T with
  | nil => simp [skScatterListAlg]
  | cons p ps ih =>
    rw [skScatterListAlg, RealAlg.andThen_eval, RealAlg.seqBind_eval, ih, List.map_cons,
      List.sum_cons]
    split_ifs with h
    · rw [get_writeTable_eval]; simp only [addAlg_eval, mulAlg_eval, readTable_eval,
        skArraySingle_apply]
      by_cases heq : idx = (⟨p.1.1.1 + p.2.1.1, Nat.lt_succ_of_le h.1⟩,
          p.1.2.1 ∪ p.2.2.1, degVecAdd p.1.2.2 p.2.2.2) <;> simp [heq, add_assoc]
    · simp

private lemma skScatterListAlg_ops_le {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (F G : MemoTable (SKArrayIdx N A L)) (ps : List (SKArrayIdx N A L × SKArrayIdx N A L))
    (T : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ) :
    (skScatterListAlg F G ps T : RealAlg ι _).ops env ≤ ps.length * (2 * L + A.card + 9) := by
  induction ps generalizing T with
  | nil => simp [skScatterListAlg]
  | cons p ps ih =>
    simp only [skScatterListAlg, RealAlg.andThen_ops, RealAlg.tick_ops, RealAlg.seqBind_ops,
      List.length_cons]
    split_ifs <;> simp only [writeTable_ops, addAlg_ops, mulAlg_ops, readTable_ops,
      RealAlg.ret_ops] <;>
      · refine (Nat.add_le_add_left (Nat.add_le_add_left (ih _) _) _).trans ?_
        rw [add_mul, one_mul]; omega

/-- Reduced polynomial multiplication in `RealAlg` by scatter-accumulating over all
`K_{b,L}^2` index pairs `(idx₁, idx₂)`, charging `O(N + 2L + 1)` discrete indexing, color-test,
and degree-reduction steps plus constant real operations per pair. -/
noncomputable def skArrayMulAlg {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (F G : MemoTable (SKArrayIdx N A L)) : RealAlg ι (MemoTable (SKArrayIdx N A L)) :=
  constZeroTable.seqBind fun T₀ ↦
    skScatterListAlg F G
      (Finset.univ : Finset (SKArrayIdx N A L × SKArrayIdx N A L)).toList T₀

/-- Exactness of `skArrayMulAlg`: every entry equals `skArrayMul F.get G.get idx`. -/
@[simp] theorem get_skArrayMulAlg_eval {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (F G : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ) (idx : SKArrayIdx N A L) :
    ((skArrayMulAlg F G : RealAlg ι _).eval env).get idx = skArrayMul F.get G.get idx := by
  unfold skArrayMulAlg
  rw [RealAlg.seqBind_eval, get_skScatterListAlg_eval, get_constZeroTable_eval, zero_add]
  let contrib : SKArrayIdx N A L × SKArrayIdx N A L → ℝ := fun p ↦
    if h : p.1.1.1 + p.2.1.1 ≤ L ∧ Disjoint p.1.2.1 p.2.2.1 then
      skArraySingle (⟨p.1.1.1 + p.2.1.1, Nat.lt_succ_of_le h.1⟩, p.1.2.1 ∪ p.2.2.1,
        degVecAdd p.1.2.2 p.2.2.2) (F.get p.1 * G.get p.2) idx
    else 0
  have hsum : ((Finset.univ : Finset (SKArrayIdx N A L × SKArrayIdx N A L)).toList.map
      contrib).sum = ∑ p : SKArrayIdx N A L × SKArrayIdx N A L, contrib p := by
    rw [← List.sum_toFinset _ (Finset.nodup_toList _)]; congr 1; ext p; simp
  rw [hsum, skArrayMul_eq_sum_single, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [contrib, apply_dite (fun X : SKArray N A L ↦ X idx), skArrayZero_apply]

private lemma skArrayMulAlg_ops_cube_le {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (F G : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ) :
    (skArrayMulAlg F G : RealAlg ι _).ops env ≤
      396 * (N + 2 * L + 1) ^ 3 * 16 ^ L * 36 ^ A.card := by
  set Ntil : ℕ := N + 2 * L + 1; set K : ℕ := Fintype.card (SKArrayIdx N A L)
  have hA : A.card ≤ N := by simpa using A.card_le_univ
  have hK1 : 1 ≤ K := by have := six_le_card_skArrayIdx N A L; omega
  have hN1 : 1 ≤ Ntil := by omega
  unfold skArrayMulAlg; rw [RealAlg.seqBind_ops, constZeroTable_ops]
  have hlen :
      ((Finset.univ : Finset (SKArrayIdx N A L × SKArrayIdx N A L)).toList).length = K * K := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod]
  have hsc : (skScatterListAlg F G _ ((constZeroTable : RealAlg ι _).eval env)).ops env ≤
      9 * Ntil * (K * K) := (skScatterListAlg_ops_le F G _ _ env).trans (by
    rw [hlen]; exact (Nat.mul_le_mul_left (K * K)
      (show 2 * L + A.card + 9 ≤ 9 * Ntil by dsimp [Ntil]; omega)).trans (le_of_eq (by ring)))
  have hinit : 1 + K ≤ 2 * Ntil * (K * K) := by
    have hKK := Nat.le_mul_self K
    have h1 := hKK.trans (Nat.le_mul_of_pos_left _ hN1)
    have h2 := (hK1.trans hKK).trans (Nat.le_mul_of_pos_left _ hN1); linarith
  calc 1 + K + (skScatterListAlg F G _ _).ops env
      ≤ 2 * Ntil * (K * K) + 9 * Ntil * (K * K) := Nat.add_le_add hinit hsc
    _ = 11 * Ntil * (K * K) := by ring
    _ ≤ 11 * Ntil * (36 * Ntil ^ 2 * 16 ^ L * 36 ^ A.card) :=
        Nat.mul_le_mul_left _ (card_skArrayIdx_sq_le N A L)
    _ = 396 * Ntil ^ 3 * 16 ^ L * 36 ^ A.card := by ring

/-- Operation-count bound `396 * (N + 2 * L + 1) ^ 4 * 16 ^ L * 36 ^ A.card` for
`skArrayMulAlg`. -/
theorem skArrayMulAlg_ops_le {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (F G : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ) :
    (skArrayMulAlg F G : RealAlg ι _).ops env ≤
      396 * (N + 2 * L + 1) ^ 4 * 16 ^ L * 36 ^ A.card :=
  (skArrayMulAlg_ops_cube_le F G env).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 396 (Nat.pow_le_pow_right (by omega) (by omega)))))

end PolynomialArrayAlgorithms

section PieceAndAssemblyAlgorithms

private noncomputable def skPiecePolyCellAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (T : SKClosedTables N A L) (idx : SKArrayIdx N A L) : RealAlg ι ℝ :=
  let z₀ : enlargedSet A := ⟨0, zero_mem_enlargedSet A⟩
  let k := idx.1.1; let S := idx.2.1; let d := idx.2.2
  addAlg (addAlg (addAlg (addAlg
    ((RealAlg.tick (A.card + 1)).andThen
      (if 3 ≤ S.card ∧ k = S.card ∧ d = fun _ ↦ 0 then readTable T.2.2.2 S else RealAlg.zero))
    (sumFinsetAlg (Finset.univ : Finset (enlargedSet A)) fun a ↦
      sumFinsetAlg (Finset.univ : Finset (enlargedSet A)) fun a' ↦
        (RealAlg.tick (A.card + 1)).andThen
          (if 0 < a.1 ∧ a.1 < a'.1 ∧ 1 ≤ S.card ∧ k = S.card + 1 ∧
              d = (fun u ↦ if u = a ∨ u = a' then 1 else 0) then
            readTable T.2.1 (a, a', S) else RealAlg.zero)))
    (sumFinsetAlg (Finset.univ : Finset (enlargedSet A)) fun a ↦
      (RealAlg.tick (A.card + 1)).andThen
        (if 0 < a.1 ∧ 2 ≤ S.card ∧ k = S.card + 1 ∧ d = (fun u ↦ if u = a then 2 else 0) then
          readTable T.2.2.1 (a, S) else RealAlg.zero)))
    (sumFinsetAlg (Finset.univ : Finset (enlargedSet A)) fun a ↦
      (RealAlg.tick (A.card + 1)).andThen
        (if 0 < a.1 ∧ 1 ≤ S.card ∧ k = S.card ∧
            d = (fun u ↦ if u = z₀ ∨ u = a then 1 else 0) then
          readTable T.2.1 (z₀, a, S) else RealAlg.zero)))
    ((RealAlg.tick (A.card + 1)).andThen
      (if 2 ≤ S.card ∧ k = S.card - 1 ∧ d = (fun u ↦ if u = z₀ then 2 else 0) then
        readTable T.2.2.1 (z₀, S) else RealAlg.zero))

private lemma skPiecePolyCellAlg_ops_le {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (T : SKClosedTables N A L) (idx : SKArrayIdx N A L) (env : ι → ℝ) :
    (skPiecePolyCellAlg N A L T idx : RealAlg ι ℝ).ops env ≤ 26 * (N + 2 * L + 1) ^ 3 := by
  set Ntil : ℕ := N + 2 * L + 1; set E : ℕ := Fintype.card (enlargedSet A)
  have hE_eq : E = A.card + 1 := by dsimp [E]; rw [Fintype.card_coe, card_enlargedSet]
  have hA : A.card ≤ N := by simpa using A.card_le_univ
  have hE_le : E ≤ Ntil := by dsimp [Ntil]; omega
  have hN1 : 1 ≤ Ntil := by omega
  have htick : ∀ (p : RealAlg ι ℝ), p.ops env ≤ 1 →
      ((RealAlg.tick (A.card + 1)).andThen p).ops env ≤ E + 1 := fun p hp ↦ by
    rw [RealAlg.andThen_ops, RealAlg.tick_ops]; omega
  have hbd : (skPiecePolyCellAlg (ι := ι) N A L T idx).ops env ≤
      9 + 11 * E + 5 * (E * E) + E * (E * E) := by
    unfold skPiecePolyCellAlg; simp only [addAlg_ops]
    refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
        (b := E + 1) (d := 1 + E * (1 + E * (E + 1 + 2) + 2))
        (htick _ (by split_ifs <;> simp))
        (sumFinsetAlg_univ_ops_le _ (1 + E * (E + 1 + 2)) env fun a ↦
          sumFinsetAlg_univ_ops_le _ (E + 1) env fun a' ↦
            htick _ (by split_ifs <;> simp))) 1)
        (d := 1 + E * (E + 1 + 2))
        (sumFinsetAlg_univ_ops_le _ (E + 1) env fun a ↦
          htick _ (by split_ifs <;> simp))) 1)
        (d := 1 + E * (E + 1 + 2))
        (sumFinsetAlg_univ_ops_le _ (E + 1) env fun a ↦
          htick _ (by split_ifs <;> simp))) 1)
      (d := E + 1) (htick _ (by split_ifs <;> simp))) 1).trans (le_of_eq (by dsimp [E]; ring))
  have hE_sq : E * E ≤ Ntil ^ 2 := by rw [sq]; exact Nat.mul_le_mul hE_le hE_le
  have hE_cu : E * (E * E) ≤ Ntil ^ 3 := by
    rw [pow_succ']; exact Nat.mul_le_mul hE_le hE_sq
  have hE_sq3 : E * E ≤ Ntil ^ 3 := hE_sq.trans (Nat.pow_le_pow_right hN1 (by omega))
  have hE_cu1 : E ≤ Ntil ^ 3 := hE_le.trans (Nat.le_self_pow (by norm_num) Ntil)
  have h1_cu : 1 ≤ Ntil ^ 3 := Nat.one_le_pow 3 Ntil hN1
  omega

/-- Polymorphic step-counted construction of the piece polynomial $\Psi_A$ from precomputed closing
tables `T : SKClosedTables N A L` (`\eqref{eq:sk-piece-polynomial}`). -/
noncomputable def skPiecePolyFromTablesAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (T : SKClosedTables N A L) : RealAlg ι (MemoTable (SKArrayIdx N A L)) :=
  buildTable (skPiecePolyCellAlg N A L T)

/-- Exactness of `skPiecePolyFromTablesAlg` when `T` stores the closing sums $p_{aa'}(S)$,
$q_a(S)$, and $\zeta(S)$. -/
theorem get_skPiecePolyFromTablesAlg_eval {ι : Type*} {M : MixedSpinOrders} (hM : M.IsSK)
    (N : ℕ) (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ)
    (ω : Interaction M N → ℝ) (T : SKClosedTables N A L) (env : ι → ℝ)
    (hPath : ∀ a a' S, T.2.1.get (a, a', S) = skPathClose hM h ω A χ a a' S)
    (hRet : ∀ a S, T.2.2.1.get (a, S) = skReturnClose hM h ω A χ a S)
    (hCyc : ∀ S, T.2.2.2.get S = skCycleClose hM h ω A χ S) (idx : SKArrayIdx N A L) :
    ((skPiecePolyFromTablesAlg N A L T : RealAlg ι _).eval env).get idx =
      skPiecePoly hM h ω A L χ idx := by
  unfold skPiecePolyFromTablesAlg skPiecePolyCellAlg
  rw [get_buildTable_eval, skPiecePoly_apply]
  simp only [addAlg_eval, sumFinsetAlg_eval, RealAlg.andThen_eval,
    apply_ite (fun q : RealAlg ι ℝ ↦ q.eval env), readTable_eval, RealAlg.zero_eval,
    hPath, hRet, hCyc]

/-- Operation-count bound `168 * (N + 2 * L + 1) ^ 4 * 16 ^ L * 36 ^ A.card` for
`skPiecePolyFromTablesAlg`. -/
theorem skPiecePolyFromTablesAlg_ops_le {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (T : SKClosedTables N A L) (env : ι → ℝ) :
    (skPiecePolyFromTablesAlg N A L T : RealAlg ι _).ops env ≤
      168 * (N + 2 * L + 1) ^ 4 * 16 ^ L * 36 ^ A.card := by
  set Ntil : ℕ := N + 2 * L + 1; set K : ℕ := Fintype.card (SKArrayIdx N A L)
  have h1 : 1 ≤ K * Ntil ^ 3 :=
    Nat.mul_pos (by have := six_le_card_skArrayIdx N A L; omega) (Nat.pow_pos (by omega))
  have hK : K ≤ K * Ntil ^ 3 := Nat.le_mul_of_pos_right K (Nat.pow_pos (by omega))
  unfold skPiecePolyFromTablesAlg
  have hbt := buildTable_ops_le_of_bound (skPiecePolyCellAlg (ι := ι) N A L T) (26 * Ntil ^ 3) env
    fun idx ↦ skPiecePolyCellAlg_ops_le N A L T idx env
  calc _ ≤ 1 + K * (26 * Ntil ^ 3 + 1) := hbt
    _ ≤ 28 * (K * Ntil ^ 3) := by linarith
    _ ≤ 28 * ((6 * Ntil * 16 ^ L * 36 ^ A.card) * Ntil ^ 3) :=
        Nat.mul_le_mul_left 28 (Nat.mul_le_mul_right (Ntil ^ 3) (card_skArrayIdx_le N A L))
    _ = 168 * Ntil ^ 4 * 16 ^ L * 36 ^ A.card := by ring

private noncomputable def skExpStepAlg {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (psi : MemoTable (SKArrayIdx N A L)) (j : ℕ)
    (acc : MemoTable (SKArrayIdx N A L) × MemoTable (SKArrayIdx N A L)) :
    RealAlg ι (MemoTable (SKArrayIdx N A L) × MemoTable (SKArrayIdx N A L)) :=
  (skArrayMulAlg acc.1 psi).seqBind fun prod ↦
    (skArraySmulAlg (invAlg (RealAlg.ofNat (j + 1))) prod).seqBind fun nextY ↦
      (skArrayAddAlg acc.2 nextY).mapSafe fun nextE ↦ (nextY, nextE)

/-- Step-counted computation of the truncated piece exponential $E_A = \sum_{j=0}^L Y_j$ from a
memoized piece polynomial `psi`. -/
noncomputable def skExpPolyFromPieceAlg {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (psi : MemoTable (SKArrayIdx N A L)) : RealAlg ι (MemoTable (SKArrayIdx N A L)) :=
  (skArrayOneAlg : RealAlg ι (MemoTable (SKArrayIdx N A L))).seqBind fun oneT ↦
    (foldRangeAlg L (oneT, oneT) (skExpStepAlg psi)).mapSafe Prod.snd

private lemma get_skExpPolyFromPieceAlg_eval {ι : Type*} {M : MixedSpinOrders} (hM : M.IsSK)
    {N : ℕ} (h : ℝ) (ω : Interaction M N → ℝ) (A : Finset (Fin N)) (L : ℕ)
    (χ : SKColoring N A L) (psi : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ)
    (hPsi : ∀ idx, psi.get idx = skPiecePoly hM h ω A L χ idx) (idx : SKArrayIdx N A L) :
    ((skExpPolyFromPieceAlg psi : RealAlg ι _).eval env).get idx =
      skExpPoly hM h ω A L χ idx := by
  unfold skExpPolyFromPieceAlg; rw [RealAlg.seqBind_eval, RealAlg.mapSafe_eval]
  set oneT : MemoTable (SKArrayIdx N A L) := (skArrayOneAlg : RealAlg ι _).eval env
  let Inv : ℕ → MemoTable (SKArrayIdx N A L) × MemoTable (SKArrayIdx N A L) → Prop :=
    fun j acc ↦ (∀ idx', acc.1.get idx' = skExpIter hM h ω A L χ j idx') ∧
      (∀ idx', acc.2.get idx' = ∑ m ∈ Finset.range (j + 1), skExpIter hM h ω A L χ m idx')
  have hInv : Inv L ((foldRangeAlg L (oneT, oneT) (skExpStepAlg psi)).eval env) := by
    refine foldRangeAlg_invariant Inv L (oneT, oneT) (skExpStepAlg psi) env
      ⟨fun _ ↦ by simp [oneT, get_skArrayOneAlg_eval, skExpIter_zero],
        fun _ ↦ by simp [oneT, get_skArrayOneAlg_eval, skExpIter_zero]⟩ ?_
    intro j _ acc ⟨hY, hE⟩
    unfold skExpStepAlg; simp only [RealAlg.seqBind_eval, RealAlg.mapSafe_eval]
    have hYnext : ∀ idx',
        (((skArraySmulAlg (invAlg (RealAlg.ofNat (j + 1)))
          ((skArrayMulAlg acc.1 psi).eval env) : RealAlg ι _).eval env).get idx') =
        skExpIter hM h ω A L χ (j + 1) idx' := fun idx' ↦ by
      simp only [get_skArraySmulAlg_eval, invAlg_eval, RealAlg.ofNat_eval, Nat.cast_add,
        Nat.cast_one, skArraySmul_apply, get_skArrayMulAlg_eval]
      rw [show acc.1.get = skExpIter hM h ω A L χ j from funext hY,
        show psi.get = skPiecePoly hM h ω A L χ from funext hPsi, skExpIter_succ, skArraySmul_apply]
    refine ⟨hYnext, fun idx' ↦ ?_⟩
    rw [get_skArrayAddAlg_eval, skArrayAdd_apply, hE idx', hYnext idx', ← Finset.sum_range_succ]
  rw [skExpPoly_apply]; exact hInv.2 idx

private lemma skExpPolyFromPieceAlg_ops_le {ι : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (psi : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ) :
    (skExpPolyFromPieceAlg psi : RealAlg ι _).ops env ≤
      483 * (N + 2 * L + 1) ^ 4 * 16 ^ L * 36 ^ A.card := by
  set Ntil : ℕ := N + 2 * L + 1; set W : ℕ := Ntil ^ 3 * 16 ^ L * 36 ^ A.card
  have hN1 : 1 ≤ Ntil := by omega
  have hW1 : 1 ≤ W := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hN1) (Nat.pow_pos (by norm_num)))
    (Nat.pow_pos (by norm_num))
  have hK_bd : Fintype.card (SKArrayIdx N A L) ≤ 6 * W :=
    (card_skArrayIdx_le_cube N A L).trans (le_of_eq (by dsimp [W, Ntil]; ring))
  have hstepB : ∀ j < L, ∀ acc, (skExpStepAlg (ι := ι) psi j acc).ops env ≤ 464 * W := by
    intro j _ acc; unfold skExpStepAlg; simp only [RealAlg.seqBind_ops, RealAlg.mapSafe_ops]
    have hmul : (skArrayMulAlg acc.1 psi : RealAlg ι _).ops env ≤ 396 * W :=
      (skArrayMulAlg_ops_cube_le acc.1 psi env).trans (le_of_eq (by dsimp [W, Ntil]; ring))
    have hsmul := skArraySmulAlg_ops_le (invAlg (RealAlg.ofNat (j + 1)))
      ((skArrayMulAlg acc.1 psi).eval env) env
    have hadd := skArrayAddAlg_ops_le acc.2 ((skArraySmulAlg (invAlg (RealAlg.ofNat (j + 1)))
      ((skArrayMulAlg acc.1 psi).eval env)).eval env) env
    have hinv : (invAlg (RealAlg.ofNat (j + 1)) : RealAlg ι ℝ).ops env = 2 := by simp
    rw [hinv] at hsmul; omega
  unfold skExpPolyFromPieceAlg; rw [RealAlg.seqBind_ops, RealAlg.mapSafe_ops]
  set oneT := (skArrayOneAlg : RealAlg ι (MemoTable (SKArrayIdx N A L))).eval env
  have hone : (skArrayOneAlg : RealAlg ι (MemoTable (SKArrayIdx N A L))).ops env ≤ 18 * Ntil * W :=
    ((skArrayOneAlg_ops_le env).trans (by omega : _ ≤ 18 * W)).trans
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left 18 (Nat.le_mul_of_pos_left W hN1))
  have hfold := (foldRangeAlg_ops_le L (464 * W) (oneT, oneT) (skExpStepAlg psi) env hstepB).trans
    (Nat.mul_le_mul (show L ≤ Ntil by dsimp [Ntil]; omega) (show 464 * W + 1 ≤ 465 * W by omega))
  calc _ ≤ 18 * Ntil * W + Ntil * (465 * W) := Nat.add_le_add hone hfold
    _ = 483 * Ntil ^ 4 * 16 ^ L * 36 ^ A.card := by dsimp [W]; ring

private noncomputable def skSingleTermFactorAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (k : ℕ) (d : enlargedSet A → Fin 6) (c : RealAlg ι ℝ) :
    RealAlg ι (MemoTable (SKArrayIdx N A L)) :=
  (memoVal c).seqBind fun cReg ↦
    buildTable fun idx ↦
      if idx = (0, ∅, fun _ ↦ 0) then
        if idx.1.1 = k ∧ idx.2.1 = ∅ ∧ idx.2.2 = d then addAlg RealAlg.one (readVal cReg)
        else RealAlg.one
      else if idx.1.1 = k ∧ idx.2.1 = ∅ ∧ idx.2.2 = d then readVal cReg
      else RealAlg.zero

private lemma get_skSingleTermFactorAlg_eval {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (k : ℕ) (d : enlargedSet A → Fin 6) (c : RealAlg ι ℝ) (env : ι → ℝ)
    (idx : SKArrayIdx N A L) :
    ((skSingleTermFactorAlg N A L k d c : RealAlg ι _).eval env).get idx =
      skArrayAdd skArrayOne (skArrayTerm k ∅ d (c.eval env)) idx := by
  unfold skSingleTermFactorAlg
  rw [RealAlg.seqBind_eval, get_buildTable_eval, skArrayAdd_apply, skArrayOne_apply,
    skArrayTerm_apply]; split_ifs <;> simp

private lemma skSingleTermFactorAlg_ops_le {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (k : ℕ) (d : enlargedSet A → Fin 6) (c : RealAlg ι ℝ) (env : ι → ℝ) (hc : c.ops env ≤ 1) :
    (skSingleTermFactorAlg N A L k d c : RealAlg ι _).ops env ≤
      5 * Fintype.card (SKArrayIdx N A L) := by
  unfold skSingleTermFactorAlg; rw [RealAlg.seqBind_ops, memoVal_ops]
  refine (Nat.add_le_add (show c.ops env + 1 ≤ 2 by omega)
    (buildTable_ops_le_of_bound _ 3 env fun idx ↦ by split_ifs <;> simp)).trans ?_
  have := six_le_card_skArrayIdx N A L; omega

private noncomputable def skAuxEdgeFactorAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (W : MemoTable (Fin (N + 1) × Fin (N + 1))) (a : Fin N) :
    RealAlg ι (MemoTable (SKArrayIdx N A L)) :=
  skSingleTermFactorAlg N A L 0 (fun u ↦ if u.1 = 0 ∨ u.1 = Fin.succ a then 1 else 0)
    (readTable W (0, Fin.succ a))

private noncomputable def skOrigEdgeFactorAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (W : MemoTable (Fin (N + 1) × Fin (N + 1))) (p : Fin N × Fin N) :
    RealAlg ι (MemoTable (SKArrayIdx N A L)) :=
  skSingleTermFactorAlg N A L 1
    (fun u ↦ if u.1 = Fin.succ p.1 ∨ u.1 = Fin.succ p.2 then 1 else 0)
    (readTable W (Fin.succ p.1, Fin.succ p.2))

private noncomputable def foldMulListAlg {ι α : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (factor : α → RealAlg ι (MemoTable (SKArrayIdx N A L))) :
    List α → MemoTable (SKArrayIdx N A L) → RealAlg ι (MemoTable (SKArrayIdx N A L))
  | [], F => RealAlg.ret F
  | x :: xs, F =>
    (RealAlg.tick 1).andThen <|
      (factor x).seqBind fun fac ↦
        (skArrayMulAlg fac F).seqBind fun F' ↦ foldMulListAlg factor xs F'

private lemma get_foldMulListAlg_eval {ι α : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (factor : α → RealAlg ι (MemoTable (SKArrayIdx N A L))) (fSpec : α → SKArray N A L)
    (xs : List α) (F : MemoTable (SKArrayIdx N A L)) (Fspec : SKArray N A L) (env : ι → ℝ)
    (hfac : ∀ x ∈ xs, ∀ idx, ((factor x).eval env).get idx = fSpec x idx)
    (hF : ∀ idx, F.get idx = Fspec idx) (idx : SKArrayIdx N A L) :
    ((foldMulListAlg factor xs F : RealAlg ι _).eval env).get idx =
      (xs.foldl (fun acc x ↦ skArrayMul (fSpec x) acc) Fspec) idx := by
  induction xs generalizing F Fspec with
  | nil => simp [foldMulListAlg, hF]
  | cons x xs ih =>
    simp only [foldMulListAlg, RealAlg.andThen_eval, RealAlg.seqBind_eval, List.foldl_cons]
    refine ih _ _ (fun y hy idx' ↦ hfac y (List.mem_cons_of_mem x hy) idx') (fun idx' ↦ ?_)
    rw [get_skArrayMulAlg_eval, show ((factor x).eval env).get = fSpec x from
      funext (hfac x List.mem_cons_self), show F.get = Fspec from funext hF]

private lemma foldMulListAlg_ops_le {ι α : Type*} {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    (factor : α → RealAlg ι (MemoTable (SKArrayIdx N A L))) (xs : List α)
    (F : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ)
    (hfac : ∀ x ∈ xs, (factor x).ops env ≤ 5 * Fintype.card (SKArrayIdx N A L))
    (hlen : xs.length ≤ (N + 2 * L + 1) ^ 2) :
    (foldMulListAlg factor xs F : RealAlg ι _).ops env ≤
      427 * (N + 2 * L + 1) ^ 5 * 16 ^ L * 36 ^ A.card := by
  set Ntil : ℕ := N + 2 * L + 1; set W : ℕ := Ntil ^ 3 * 16 ^ L * 36 ^ A.card
  have hN1 : 1 ≤ Ntil := by omega
  have hW1 : 1 ≤ W := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hN1) (Nat.pow_pos (by norm_num)))
    (Nat.pow_pos (by norm_num))
  have hK_bd : Fintype.card (SKArrayIdx N A L) ≤ 6 * W :=
    (card_skArrayIdx_le_cube N A L).trans (le_of_eq (by dsimp [W, Ntil]; ring))
  have hstep : 1 + 5 * Fintype.card (SKArrayIdx N A L) + 396 * W ≤ 427 * W := by omega
  have hind : ∀ (ys : List α) (G : MemoTable (SKArrayIdx N A L)),
      (∀ y ∈ ys, (factor y).ops env ≤ 5 * Fintype.card (SKArrayIdx N A L)) →
      (foldMulListAlg factor ys G : RealAlg ι _).ops env ≤ ys.length * (427 * W) := by
    intro ys G hys
    induction ys generalizing G with
    | nil => simp [foldMulListAlg]
    | cons y ys ih =>
      simp only [foldMulListAlg, RealAlg.andThen_ops, RealAlg.tick_ops, RealAlg.seqBind_ops,
        List.length_cons]
      have hy := hys y List.mem_cons_self
      have hm : (skArrayMulAlg ((factor y).eval env) G : RealAlg ι _).ops env ≤ 396 * W :=
        (skArrayMulAlg_ops_cube_le ((factor y).eval env) G env).trans
          (le_of_eq (by dsimp [W, Ntil]; ring))
      have hrest := ih ((skArrayMulAlg ((factor y).eval env) G).eval env)
        fun z hz ↦ hys z (List.mem_cons_of_mem y hz)
      rw [add_mul, one_mul]; linarith
  calc _ ≤ xs.length * (427 * W) := hind xs F hfac
    _ ≤ Ntil ^ 2 * (427 * W) := Nat.mul_le_mul_right _ hlen
    _ = 427 * Ntil ^ 5 * 16 ^ L * 36 ^ A.card := by dsimp [W]; ring

/-- Polymorphic step-counted construction of the assembled polynomial $F_A$ (`skAssembledPoly`)
from precomputed closing tables `T : SKClosedTables N A L`. -/
noncomputable def skAssembledPolyFromTablesAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (T : SKClosedTables N A L) : RealAlg ι (MemoTable (SKArrayIdx N A L)) :=
  (skPiecePolyFromTablesAlg N A L T).seqBind fun psiT ↦
    (skExpPolyFromPieceAlg psiT).seqBind fun expT ↦
      (foldMulListAlg (skAuxEdgeFactorAlg N A L T.1) (skBranchList A) expT).seqBind fun auxT ↦
        foldMulListAlg (skOrigEdgeFactorAlg N A L T.1) (skBranchPairs A) auxT

/-- Exactness of `skAssembledPolyFromTablesAlg`: every entry equals `skAssembledPoly`. -/
theorem get_skAssembledPolyFromTablesAlg_eval {ι : Type*} {M : MixedSpinOrders} (hM : M.IsSK)
    (N : ℕ) (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ)
    (ω : Interaction M N → ℝ) (T : SKClosedTables N A L) (env : ι → ℝ)
    (hW : ∀ u v : Fin (N + 1), T.1.get (u, v) = augPairWeight hM h ω u v)
    (hPath : ∀ a a' S, T.2.1.get (a, a', S) = skPathClose hM h ω A χ a a' S)
    (hRet : ∀ a S, T.2.2.1.get (a, S) = skReturnClose hM h ω A χ a S)
    (hCyc : ∀ S, T.2.2.2.get S = skCycleClose hM h ω A χ S) (idx : SKArrayIdx N A L) :
    ((skAssembledPolyFromTablesAlg N A L T : RealAlg ι _).eval env).get idx =
      skAssembledPoly hM h ω A L χ idx := by
  unfold skAssembledPolyFromTablesAlg; simp only [RealAlg.seqBind_eval]
  set psiT := (skPiecePolyFromTablesAlg N A L T : RealAlg ι _).eval env
  set expT := (skExpPolyFromPieceAlg psiT : RealAlg ι _).eval env
  have hPsi : ∀ idx', psiT.get idx' = skPiecePoly hM h ω A L χ idx' :=
    get_skPiecePolyFromTablesAlg_eval hM N A L χ h ω T env hPath hRet hCyc
  have hExp : ∀ idx', expT.get idx' = skExpPoly hM h ω A L χ idx' :=
    get_skExpPolyFromPieceAlg_eval hM h ω A L χ psiT env hPsi
  have hAux : ∀ idx', ((foldMulListAlg (skAuxEdgeFactorAlg N A L T.1)
      (skBranchList A) expT : RealAlg ι _).eval env).get idx' =
      skAuxUpdatedPoly hM h ω A L χ idx' := fun idx' ↦ by
    rw [skAuxUpdatedPoly_def]
    refine get_foldMulListAlg_eval _ (skAuxEdgeFactor hM h ω A L) (skBranchList A) expT
      (skExpPoly hM h ω A L χ) env (fun a _ idx'' ↦ ?_) hExp idx'
    unfold skAuxEdgeFactorAlg
    rw [get_skSingleTermFactorAlg_eval, skAuxEdgeFactor_def, readTable_eval, hW]
  rw [skAssembledPoly_def]
  refine get_foldMulListAlg_eval _ (fun p ↦ skOrigEdgeFactor hM h ω A L p.1 p.2)
    (skBranchPairs A) _ (skAuxUpdatedPoly hM h ω A L χ) env (fun p _ idx'' ↦ ?_) hAux idx
  unfold skOrigEdgeFactorAlg
  rw [get_skSingleTermFactorAlg_eval, skOrigEdgeFactor_def, readTable_eval, hW]

/-- Operation-count bound `1505 * (N + 2 * L + 1) ^ 5 * 16 ^ L * 36 ^ A.card` for
`skAssembledPolyFromTablesAlg`. -/
theorem skAssembledPolyFromTablesAlg_ops_le {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (T : SKClosedTables N A L) (env : ι → ℝ) :
    (skAssembledPolyFromTablesAlg N A L T : RealAlg ι _).ops env ≤
      1505 * (N + 2 * L + 1) ^ 5 * 16 ^ L * 36 ^ A.card := by
  set Ntil : ℕ := N + 2 * L + 1
  have hN1 : 1 ≤ Ntil := by omega
  have hA : A.card ≤ Ntil := by
    have := A.card_le_univ; rw [Fintype.card_fin] at this; dsimp [Ntil]; omega
  unfold skAssembledPolyFromTablesAlg; simp only [RealAlg.seqBind_ops]
  set psiT := (skPiecePolyFromTablesAlg (ι := ι) N A L T).eval env
  set expT := (skExpPolyFromPieceAlg psiT).eval env
  set auxT :=
    (foldMulListAlg (skAuxEdgeFactorAlg (ι := ι) N A L T.1) (skBranchList A) expT).eval env
  have h1 := (skPiecePolyFromTablesAlg_ops_le (ι := ι) N A L T env).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 168 (Nat.pow_le_pow_right hN1 (show 4 ≤ 5 by
      omega)))))
  have h2 := (skExpPolyFromPieceAlg_ops_le (ι := ι) psiT env).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 483 (Nat.pow_le_pow_right hN1 (show 4 ≤ 5 by
      omega)))))
  have h3 := foldMulListAlg_ops_le (skAuxEdgeFactorAlg (ι := ι) N A L T.1) (skBranchList A)
    expT env (fun a _ ↦ skSingleTermFactorAlg_ops_le N A L _ _ _ env (by simp))
    (by rw [length_skBranchList]; exact hA.trans (Nat.le_self_pow (by norm_num) Ntil))
  have h4 := foldMulListAlg_ops_le (skOrigEdgeFactorAlg (ι := ι) N A L T.1) (skBranchPairs A)
    auxT env (fun p _ ↦ skSingleTermFactorAlg_ops_le N A L _ _ _ env (by simp))
    ((length_skBranchPairs_le A).trans (by rw [sq]; exact Nat.mul_le_mul hA hA))
  calc _ ≤ 168 * Ntil ^ 5 * 16 ^ L * 36 ^ A.card + (483 * Ntil ^ 5 * 16 ^ L * 36 ^ A.card +
        (427 * (N + 2 * L + 1) ^ 5 * 16 ^ L * 36 ^ A.card +
          427 * (N + 2 * L + 1) ^ 5 * 16 ^ L * 36 ^ A.card)) :=
        Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 h4))
    _ = 1505 * (N + 2 * L + 1) ^ 5 * 16 ^ L * 36 ^ A.card := by dsimp [Ntil]; ring

/-- Extract the accepting coefficient sums $\sum_{d_0 \in \{0, 2, 4\}} F(k, S, d^{(d_0)})$ across
all `(k, S) : Fin (L + 1) × Finset (Fin (2 * L))` (`\eqref{eq:sk-accepting-coefficient}`). -/
noncomputable def skAcceptingSumAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (F : MemoTable (SKArrayIdx N A L)) :
    RealAlg ι (MemoTable (Fin (L + 1) × Finset (Fin (2 * L)))) :=
  buildTable fun p ↦
    sumFinsetAlg ({0, 2, 4} : Finset (Fin 6)) fun d₀ ↦
      readTable F (p.1, p.2, skAcceptingDeg N A d₀)

/-- Exactness of `skAcceptingSumAlg`: every entry `(k, S)` equals `skAcceptingSum F.get k S`. -/
@[simp] theorem get_skAcceptingSumAlg_eval {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (F : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ) (k : Fin (L + 1))
    (S : Finset (Fin (2 * L))) :
    ((skAcceptingSumAlg N A L F : RealAlg ι _).eval env).get (k, S) =
      skAcceptingSum F.get k S := by
  unfold skAcceptingSumAlg; simp [skAcceptingSum_def]

private lemma skAcceptingSumAlg_ops_le {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (F : MemoTable (SKArrayIdx N A L)) (env : ι → ℝ) :
    (skAcceptingSumAlg N A L F : RealAlg ι _).ops env ≤
      12 * (N + 2 * L + 1) * 16 ^ L * 36 ^ A.card := by
  set Ntil : ℕ := N + 2 * L + 1; set M : ℕ := Ntil * 16 ^ L * 36 ^ A.card
  have hcard3 : ({0, 2, 4} : Finset (Fin 6)).card = 3 := by decide
  have hK : Fintype.card (Fin (L + 1) × Finset (Fin (2 * L))) ≤ Ntil * 16 ^ L := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, pow_mul]
    exact Nat.mul_le_mul (by dsimp [Ntil]; omega) (Nat.pow_le_pow_left (by norm_num) L)
  have h1 : 1 ≤ M :=
    Nat.mul_pos (Nat.mul_pos (by dsimp [Ntil]; omega) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos (by norm_num))
  have hK36 : Fintype.card (Fin (L + 1) × Finset (Fin (2 * L))) ≤ M :=
    hK.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num) : 1 ≤ 36 ^ A.card))
  unfold skAcceptingSumAlg
  refine (buildTable_ops_le_of_bound _ 10 env fun p ↦ ?_).trans ?_
  · have hs := sumFinsetAlg_ops_le ({0, 2, 4} : Finset (Fin 6))
      (fun d₀ ↦ readTable (ι := ι) F (p.1, p.2, skAcceptingDeg N A d₀)) env
    simp only [readTable_ops, Finset.sum_const, smul_eq_mul, mul_one, hcard3] at hs; omega
  · exact (show 1 + Fintype.card (Fin (L + 1) × Finset (Fin (2 * L))) * (10 + 1) ≤ 12 * M by
      omega).trans (le_of_eq (by dsimp [M, Ntil]; ring))

end PieceAndAssemblyAlgorithms

section MainColorfulAlgorithm

/-- Operation-count constant for computing $f_A^\chi(k, S)$ from precomputed closing tables
`T : SKClosedTables N A L`. -/
def skColorfulFromTablesCostConst : ℝ := 1517
/-- Definitional unfolding of `skColorfulFromTablesCostConst`. -/
lemma skColorfulFromTablesCostConst_def : skColorfulFromTablesCostConst = 1517 := by
  unfold skColorfulFromTablesCostConst; rfl
/-- Positivity of `skColorfulFromTablesCostConst`. -/
lemma skColorfulFromTablesCostConst_pos : 0 < skColorfulFromTablesCostConst := by
  rw [skColorfulFromTablesCostConst_def]; positivity

/-- Polymorphic step-counted computation of all colorful graph sums $f_A^\chi(k, S)$ from
precomputed closing tables `T : SKClosedTables N A L`. -/
noncomputable def skColorfulFromTablesAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (T : SKClosedTables N A L) :
    RealAlg ι (MemoTable (Fin (L + 1) × Finset (Fin (2 * L)))) :=
  (skAssembledPolyFromTablesAlg N A L T).seqBind (skAcceptingSumAlg N A L)

/-- Exactness of `skColorfulFromTablesAlg`: whenever `T` stores $\omega_{uv}$ and the closing
sums $p_{aa'}(S)$, $q_a(S)$, and $\zeta(S)$, every entry `(k, S)` equals
`colorfulGraphSum h ω A χ k.1 S`. -/
theorem get_skColorfulFromTablesAlg_eval {ι : Type*} {M : MixedSpinOrders} (hM : M.IsSK)
    (N : ℕ) (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ)
    (ω : Interaction M N → ℝ) (T : SKClosedTables N A L) (env : ι → ℝ)
    (hW : ∀ u v : Fin (N + 1), T.1.get (u, v) = augPairWeight hM h ω u v)
    (hPath : ∀ a a' S, T.2.1.get (a, a', S) = skPathClose hM h ω A χ a a' S)
    (hRet : ∀ a S, T.2.2.1.get (a, S) = skReturnClose hM h ω A χ a S)
    (hCyc : ∀ S, T.2.2.2.get S = skCycleClose hM h ω A χ S)
    (k : Fin (L + 1)) (S : Finset (Fin (2 * L))) :
    (((skColorfulFromTablesAlg N A L T : RealAlg ι _).eval env).get (k, S)) =
      colorfulGraphSum h ω A χ k.1 S := by
  unfold skColorfulFromTablesAlg; rw [RealAlg.seqBind_eval, get_skAcceptingSumAlg_eval]
  have hAsm : ((skAssembledPolyFromTablesAlg N A L T : RealAlg ι _).eval env).get =
      skAssembledPoly hM h ω A L χ :=
    funext (get_skAssembledPolyFromTablesAlg_eval hM N A L χ h ω T env hW hPath hRet hCyc)
  rw [hAsm, skAcceptingSum_eq_colorfulGraphSum]

/-- Operation-count bound `skColorfulFromTablesCostConst * (N + 2L + 1)^6 * 16^L * 36^|A|` for
`skColorfulFromTablesAlg`. -/
theorem skColorfulFromTablesAlg_ops_le {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (T : SKClosedTables N A L) (env : ι → ℝ) :
    ((skColorfulFromTablesAlg N A L T : RealAlg ι _).ops env : ℝ) ≤
      skColorfulFromTablesCostConst * ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 6 * (16 : ℝ) ^ L *
        (36 : ℝ) ^ A.card := by
  set Ntil : ℕ := N + 2 * L + 1; have hN1 : 1 ≤ Ntil := by omega
  have hnat : (skColorfulFromTablesAlg N A L T : RealAlg ι _).ops env ≤
      1517 * Ntil ^ 6 * 16 ^ L * 36 ^ A.card := by
    unfold skColorfulFromTablesAlg; rw [RealAlg.seqBind_ops]
    have h1 := (skAssembledPolyFromTablesAlg_ops_le (ι := ι) N A L T env).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 1505 (Nat.pow_le_pow_right hN1 (show 5 ≤ 6 by omega)))))
    have h2 := (skAcceptingSumAlg_ops_le (ι := ι) N A L
      ((skAssembledPolyFromTablesAlg N A L T).eval env) env).trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left 12 (Nat.le_self_pow (by norm_num : 6 ≠ 0) Ntil))))
    calc _ ≤ 1505 * Ntil ^ 6 * 16 ^ L * 36 ^ A.card +
          12 * Ntil ^ 6 * 16 ^ L * 36 ^ A.card := Nat.add_le_add h1 h2
      _ = 1517 * Ntil ^ 6 * 16 ^ L * 36 ^ A.card := by ring
  rw [skColorfulFromTablesCostConst_def]; exact_mod_cast hnat

/-- Explicit deterministic operation-count constant $C_{\mathrm{alg}}$ in
`\eqref{eq:sk-colorful-cost}`. -/
def skColorfulCostConst : ℝ := skClosedTablesCostConst + skColorfulFromTablesCostConst
/-- Definitional unfolding of `skColorfulCostConst`. -/
lemma skColorfulCostConst_def :
    skColorfulCostConst = skClosedTablesCostConst + skColorfulFromTablesCostConst := by
  unfold skColorfulCostConst; rfl
/-- Positivity of `skColorfulCostConst` (`0 < C_alg`). -/
lemma skColorfulCostConst_pos : 0 < skColorfulCostConst := by
  rw [skColorfulCostConst_def]
  exact add_pos skClosedTablesCostConst_pos skColorfulFromTablesCostConst_pos

/-- End-to-end deterministic step-counted algorithm computing all colorful graph sums
$f_A^\chi(k, S)$ for $0 \le k \le L$ and $S \subseteq [2L]$ by combining `skClosedTablesAlg` with
`skColorfulFromTablesAlg`. -/
noncomputable def skColorfulAlg {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) :
    RealAlg (Unit ⊕ Interaction M N) (MemoTable (Fin (L + 1) × Finset (Fin (2 * L)))) :=
  (skClosedTablesAlg hM N A L χ).seqBind (skColorfulFromTablesAlg N A L)

/-- Exactness of `skColorfulAlg`: for any external field `h` and pair weights `ω`, every entry
`(k, S)` equals `colorfulGraphSum h ω A χ k.1 S` (`\eqref{eq:sk-colorful-identity}`). -/
@[simp] theorem get_skColorfulAlg_eval {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ) (ω : Interaction M N → ℝ)
    (k : Fin (L + 1)) (S : Finset (Fin (2 * L))) :
    ((skColorfulAlg hM N A L χ).eval (Sum.elim (fun _ ↦ h) ω)).get (k, S) =
      colorfulGraphSum h ω A χ k.1 S := by
  unfold skColorfulAlg; rw [RealAlg.seqBind_eval]
  exact get_skColorfulFromTablesAlg_eval hM N A L χ h ω _ _
    (skClosedTablesAlg_pair_eval hM N A L χ h ω)
    (skClosedTablesAlg_path_eval hM N A L χ h ω)
    (skClosedTablesAlg_return_eval hM N A L χ h ω)
    (skClosedTablesAlg_cycle_eval hM N A L χ h ω) k S

/-- Operation-count bound `\eqref{eq:sk-colorful-cost}`: `skColorfulAlg` uses at most
`skColorfulCostConst * (N + 2L + 1)^6 * 16^L * 36^|A|` operations across all `k, S`. -/
theorem skColorfulAlg_ops_le {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ) (ω : Interaction M N → ℝ) :
    ((skColorfulAlg hM N A L χ).ops (Sum.elim (fun _ ↦ h) ω) : ℝ) ≤
      skColorfulCostConst * ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 6 * (16 : ℝ) ^ L *
        (36 : ℝ) ^ A.card := by
  set env : Unit ⊕ Interaction M N → ℝ := Sum.elim (fun _ ↦ h) ω
  have h1 := skClosedTablesAlg_ops_le hM N A L χ h ω
  have h2 := skColorfulFromTablesAlg_ops_le N A L ((skClosedTablesAlg hM N A L χ).eval env) env
  have hC1_nn : 0 ≤ skClosedTablesCostConst * ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 6 :=
    mul_nonneg skClosedTablesCostConst_pos.le (by positivity)
  have h1' : ((skClosedTablesAlg hM N A L χ).ops env : ℝ) ≤
      skClosedTablesCostConst * ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 6 * (16 : ℝ) ^ L *
        (36 : ℝ) ^ A.card :=
    h1.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) L) hC1_nn).trans
      (le_mul_of_one_le_right (mul_nonneg hC1_nn (by positivity)) (one_le_pow₀ (by norm_num))))
  unfold skColorfulAlg; rw [RealAlg.seqBind_ops, Nat.cast_add, skColorfulCostConst_def]; linarith

end MainColorfulAlgorithm

end Papers.arxiv_2610_37630
