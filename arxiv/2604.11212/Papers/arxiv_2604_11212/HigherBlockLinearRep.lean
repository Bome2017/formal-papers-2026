module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11212.LinearRepresentations
public import Papers.arxiv_2604_11212.SoficMeasures

import Mathlib.Tactic.Ring

/-!
# Linear Representations of `1`-Step and Higher-Block Markov Measures

This module develops the linear-representation infrastructure supporting Holland's criterion
(Theorem 4.4) in Marie-Pierre Béal, Vincent Jugé, Eugene Gilburg,
Jean Mairesse, and Dominique Perrin, *Sofic measures* (`arXiv:2604.11212v2`, Section 4):

* **Outer-product and `1`-step Markov representations**: `dotProduct_mulVec_vecMulVec`,
  `oneStepMarkovRep_rowAction`, and `oneStepMarkovRep_properties` construct an `|A|`-dimensional
  `TauCeti.LinearRepresentation` computing `markovWordFun v M` whose transition matrices all
  have rank at most `1`.
* **Higher-block overlap chains and word measures**: `BlockOverlap`, `ValidHigherBlockList`,
  `projHigherBlockChain`, and `wordMeasure_twoSidedHigherBlock_cons` compute word measures on the
  two-sided higher-block shift `Y.twoSidedHigherBlock hk` for an arbitrary subshift
  `Y : Subshift A ℤ` and measure `ν : Measure Y`.
* **Higher-block Markov representations**: `higherBlockMarkovRep`,
  `higherBlockMarkovRep_rowAction`, and `higherBlockMarkovRep_properties` construct an
  `|A|^k`-dimensional linear representation computing `wordMeasure ν` for any shift-invariant
  measure `ν` on `Y` whose `k`-block factor on `Y.twoSidedHigherBlock hk` is `1`-step Markov,
  such that every word matrix of length `k` has rank at most `1`.

## Source correspondence
* `soficMeasures.tex`, Section 4:
  - Proof of Theorem 4.4 (`\label{theoremHolland}`, lines 606–650): `oneStepMarkovRep_properties`,
    `wordMeasure_twoSidedHigherBlock_cons`, `higherBlockMarkovRep`,
    `higherBlockMarkovRep_properties`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set SymbolicDynamics.FullShift

namespace Papers.arxiv_2604_11212

/-! ### 1. Outer Products and `1`-Step Markov Linear Representations -/

section OneStepMarkovRep

/-- Outer-product bilinear evaluation `x ⬝ᵥ ((c ⊗ l) *ᵥ y) = (x ⬝ᵥ c) * (l ⬝ᵥ y)`. -/
theorem dotProduct_mulVec_vecMulVec {n : ℕ} (x c l y : Fin n → ℝ) :
    dotProduct x (Matrix.mulVec (Matrix.vecMulVec c l) y) = dotProduct x c * dotProduct l y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec, Matrix.of_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Last element of a non-empty snoc list `w ++ [a]`. -/
theorem getLastD_append_singleton {α : Type*} (w : List α) (a d : α) :
    (w ++ [a]).getLastD d = a := by
  induction w generalizing d with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons _ _ => exact ih x

private lemma getLastD_eq_getLast_of_pos {α : Type*} :
    ∀ (l : List α) (d : α) (hl : 0 < l.length), l.getLastD d = l[l.length - 1]
  | [], _, hl => absurd hl (lt_irrefl 0)
  | [_], _, _ => rfl
  | _ :: y :: xs, _, _ => getLastD_eq_getLast_of_pos (y :: xs) y (by simp)

/-- Left row-vector action of the `|A|`-state linear representation associated with a `1`-step
Markov pair `(v, M)` on `A`. -/
theorem oneStepMarkovRep_rowAction {A : Type*} [Fintype A] [DecidableEq A]
    (v : A → ℝ) (M : Matrix A A ℝ) (hp : IsMarkovPairUnrestricted v M) (w : List A) :
    let m := Fintype.card A
    let e : Fin m ≃ A := (Fintype.equivFin A).symm
    let rep : TauCeti.LinearRepresentation A (Fin m) ℝ :=
      { init := fun i ↦ v (e i)
        transition := fun a ↦ Matrix.of fun i j ↦ if a = e j then M (e i) (e j) else 0
        final := fun _ ↦ 1 }
    ∀ j : Fin m,
      rep.evalVec w j =
        match w with
        | [] => v (e j)
        | _ :: _ => if e j = w.getLastD (e j) then markovWordFun v M w else 0 := by
  intro m e rep
  induction w using List.reverseRecOn with
  | nil =>
    intro j
    rw [TauCeti.LinearRepresentation.evalVec_nil]
  | append_singleton w a ih =>
    intro j
    rw [evalVec_append_vecMul, TauCeti.LinearRepresentation.matrixWord_singleton]
    have hlast : (w ++ [a]).getLastD (e j) = a := getLastD_append_singleton w a (e j)
    have hne : w ++ [a] ≠ [] := by simp
    cases hEq : w ++ [a] with
    | nil => exact absurd hEq hne
    | cons b bs =>
      have hlast' : (b :: bs).getLastD (e j) = a := by rw [← hEq, hlast]
      have htr : ∀ i j' : Fin m,
          rep.transition a i j' = if a = e j' then M (e i) (e j') else 0 := fun _ _ ↦ rfl
      dsimp only
      rw [hlast']
      simp only [Matrix.vecMul, dotProduct, htr, mul_ite, mul_zero]
      by_cases hja : e j = a
      · simp only [hja, ↓reduceIte]
        rw [Finset.sum_congr rfl fun i _ ↦ congrArg (· * M (e i) a) (ih i)]
        cases w with
        | nil =>
          rw [← hEq]
          simp only [List.nil_append, markovWordFun_cons, markovTransitionProd_nil, mul_one]
          rw [e.sum_comp (fun x ↦ v x * M x a)]
          simpa [Matrix.vecMul, dotProduct] using congrFun hp.stationary a
        | cons c cs =>
          have hlast_c : ∀ d : A, (c :: cs).getLastD d = (c :: cs).getLastD c := fun d ↦ by
            cases cs <;> rfl
          have hsingle :
              ∑ i : Fin m,
                (if e i = (c :: cs).getLastD (e i) then markovWordFun v M (c :: cs) else 0) *
                  M (e i) a =
              markovWordFun v M (c :: cs) * M ((c :: cs).getLastD c) a := by
            rw [Finset.sum_eq_single (e.symm ((c :: cs).getLastD c))]
            · rw [e.apply_symm_apply, hlast_c ((c :: cs).getLastD c),
                ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            · intro i _ hi
              have hne_last : e i ≠ (c :: cs).getLastD (e i) := by
                rw [hlast_c]
                exact fun heq ↦ hi (e.symm_apply_eq.mpr heq.symm).symm
              simp only [hne_last, ↓reduceIte, zero_mul]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          rw [hsingle, ← hEq, markovWordFun_append_singleton]
      · have haja : a ≠ e j := Ne.symm hja
        simp [hja, haja]

/-- The `|A|`-dimensional linear representation of a `1`-step Markov pair `(v, M)` computes
`markovWordFun v M` and has every letter matrix `rep.transition a` of rank at most `1`. -/
theorem oneStepMarkovRep_properties {A : Type*} [Fintype A] [DecidableEq A]
    (v : A → ℝ) (M : Matrix A A ℝ) (hp : IsMarkovPairUnrestricted v M) :
    let m := Fintype.card A
    let e : Fin m ≃ A := (Fintype.equivFin A).symm
    let rep : TauCeti.LinearRepresentation A (Fin m) ℝ :=
      { init := fun i ↦ v (e i)
        transition := fun a ↦ Matrix.of fun i j ↦ if a = e j then M (e i) (e j) else 0
        final := fun _ ↦ 1 }
    (∀ w : List A, rep.eval w = markovWordFun v M w) ∧
      (∀ a : A, (rep.transition a).rank ≤ 1) := by
  intro m e rep
  refine ⟨fun w ↦ ?_, fun a ↦ ?_⟩
  · rw [TauCeti.LinearRepresentation.eval_def]
    simp only [dotProduct, rep, mul_one]
    rw [Finset.sum_congr rfl fun j _ ↦ oneStepMarkovRep_rowAction v M hp w j]
    cases w with
    | nil =>
      rw [e.sum_comp v, hp.probDist.sum_eq_one, markovWordFun_nil]
    | cons a u =>
      dsimp only
      have hlast_const : ∀ j : Fin m,
          (a :: u).getLastD ((Fintype.equivFin A).symm j) = (a :: u).getLastD a := fun j ↦ by
        cases u <;> rfl
      simp_rw [hlast_const]
      rw [Finset.sum_eq_single (e.symm ((a :: u).getLastD a))]
      · simp [e]
      · intro j _ hj
        have hne : (Fintype.equivFin A).symm j ≠ (a :: u).getLastD a := fun heq ↦
          hj (e.symm_apply_eq.mpr heq.symm).symm
        simp only [hne, ↓reduceIte]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  · have houter : rep.transition a =
        Matrix.vecMulVec (fun i : Fin m ↦ M (e i) a)
          (fun j : Fin m ↦ if j = e.symm a then (1 : ℝ) else 0) := by
      ext i j
      simp only [rep, Matrix.of_apply, Matrix.vecMulVec]
      by_cases hja : j = e.symm a
      · subst hja
        simp
      · have heja : a ≠ e j := fun heq ↦ hja (e.symm_apply_eq.mpr heq).symm
        simp [hja, heja]
    rw [houter]
    exact Matrix.rank_vecMulVec_le _ _

end OneStepMarkovRep

/-! ### 2. Higher-Block Overlap Chains and Word Measures -/

section HigherBlockChains

/-- Overlap consistency predicate between two consecutive `k`-blocks `u, u' : Fin k → A`. -/
def BlockOverlap {A : Type*} {k : ℕ} (u u' : Fin k → A) : Prop :=
  ∀ (j : ℕ) (hj : j + 1 < k), u ⟨j + 1, hj⟩ = u' ⟨j, Nat.lt_of_succ_lt hj⟩

/-- Definitional expansion of `BlockOverlap`. -/
theorem blockOverlap_def {A : Type*} {k : ℕ} (u u' : Fin k → A) :
    BlockOverlap u u' =
      ∀ (j : ℕ) (hj : j + 1 < k), u ⟨j + 1, hj⟩ = u' ⟨j, Nat.lt_of_succ_lt hj⟩ := rfl

/-- Characterization of `BlockOverlap`. -/
@[simp]
theorem blockOverlap_iff {A : Type*} {k : ℕ} {u u' : Fin k → A} :
    BlockOverlap u u' ↔
      ∀ (j : ℕ) (hj : j + 1 < k), u ⟨j + 1, hj⟩ = u' ⟨j, Nat.lt_of_succ_lt hj⟩ := Iff.rfl

/-- Decidability of `BlockOverlap` when `A` has decidable equality. -/
instance instDecidableBlockOverlap {A : Type*} [DecidableEq A] {k : ℕ} (u u' : Fin k → A) :
    Decidable (BlockOverlap u u') :=
  decidable_of_iff
    (∀ j : Fin k, if hj : j.1 + 1 < k then u ⟨j.1 + 1, hj⟩ = u' j else True)
    ⟨fun h j hj ↦ by simpa [hj] using h ⟨j, Nat.lt_of_succ_lt hj⟩,
     fun h j ↦ by
       by_cases hj : j.1 + 1 < k
       · simp [hj, h j.1 hj]
       · simp [hj]⟩

/-- Overlap consistency predicate along a finite list of `k`-blocks `U : List (Fin k → A)`. -/
def ValidHigherBlockList {A : Type*} {k : ℕ} (U : List (Fin k → A)) : Prop :=
  ∀ (t : ℕ) (ht : t + 1 < U.length) (j : ℕ) (hj : j + 1 < k),
    (U[t]'(Nat.lt_of_succ_lt ht)) ⟨j + 1, hj⟩ = (U[t + 1]'ht) ⟨j, Nat.lt_of_succ_lt hj⟩

/-- Definitional expansion of `ValidHigherBlockList`. -/
theorem validHigherBlockList_def {A : Type*} {k : ℕ} (U : List (Fin k → A)) :
    ValidHigherBlockList U =
      ∀ (t : ℕ) (ht : t + 1 < U.length) (j : ℕ) (hj : j + 1 < k),
        (U[t]'(Nat.lt_of_succ_lt ht)) ⟨j + 1, hj⟩ =
          (U[t + 1]'ht) ⟨j, Nat.lt_of_succ_lt hj⟩ := rfl

/-- Characterization of `ValidHigherBlockList`. -/
theorem validHigherBlockList_iff {A : Type*} {k : ℕ} {U : List (Fin k → A)} :
    ValidHigherBlockList U ↔
      ∀ (t : ℕ) (ht : t + 1 < U.length) (j : ℕ) (hj : j + 1 < k),
        (U[t]'(Nat.lt_of_succ_lt ht)) ⟨j + 1, hj⟩ =
          (U[t + 1]'ht) ⟨j, Nat.lt_of_succ_lt hj⟩ := Iff.rfl

/-- Decidability of `ValidHigherBlockList` when `A` has decidable equality. -/
instance instDecidableValidHigherBlockList {A : Type*} [DecidableEq A] {k : ℕ}
    (U : List (Fin k → A)) : Decidable (ValidHigherBlockList U) :=
  decidable_of_iff
    (∀ t : Fin U.length, if ht : t.1 + 1 < U.length then
      BlockOverlap (U[t.1]'t.2) (U[t.1 + 1]'ht) else True)
    ⟨fun h t ht j hj ↦ by
      have ht' := h ⟨t, Nat.lt_of_succ_lt ht⟩
      simp only [ht, ↓reduceDIte] at ht'
      exact ht' j hj,
     fun h t ↦ by
       by_cases ht : t.1 + 1 < U.length
       · simp only [ht, ↓reduceDIte]
         exact fun j hj ↦ h t.1 ht j hj
       · simp [ht]⟩

/-- Any singleton list of `k`-blocks is overlap-consistent. -/
@[simp]
theorem validHigherBlockList_singleton {A : Type*} {k : ℕ} (u : Fin k → A) :
    ValidHigherBlockList [u] := fun _ ht _ _ ↦ by simp at ht

/-- Projection of a non-empty chain `u :: U` of `k`-blocks to a word in `A*` of length
`k + U.length`. -/
def projHigherBlockChain {A : Type*} {k : ℕ} (hk : 0 < k)
    (u : Fin k → A) (U : List (Fin k → A)) : List A :=
  List.ofFn u ++ U.map (fun b ↦ b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)

/-- Definitional expansion of `projHigherBlockChain`. -/
theorem projHigherBlockChain_def {A : Type*} {k : ℕ} (hk : 0 < k)
    (u : Fin k → A) (U : List (Fin k → A)) :
    projHigherBlockChain hk u U =
      List.ofFn u ++ U.map (fun b ↦ b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) := rfl

/-- Projection of a singleton block chain `[u]` is `List.ofFn u`. -/
@[simp]
theorem projHigherBlockChain_nil {A : Type*} {k : ℕ} (hk : 0 < k) (u : Fin k → A) :
    projHigherBlockChain hk u [] = List.ofFn u := by
  simp [projHigherBlockChain]

/-- Characterization of `ValidHigherBlockList (u₁ :: u₂ :: U)` via head overlap and tail
consistency. -/
theorem validHigherBlockList_cons_cons_iff {A : Type*} {k : ℕ}
    (u₁ u₂ : Fin k → A) (U : List (Fin k → A)) :
    ValidHigherBlockList (u₁ :: u₂ :: U) ↔
      BlockOverlap u₁ u₂ ∧ ValidHigherBlockList (u₂ :: U) := by
  constructor
  · intro h
    refine ⟨fun j hj ↦ h 0 (by simp) j hj, fun t ht j hj ↦ ?_⟩
    exact h (t + 1) (by simp at ht ⊢; omega) j hj
  · rintro ⟨hov, htail⟩ t ht j hj
    cases t with
    | zero => exact hov j hj
    | succ t => exact htail t (by simp at ht ⊢; omega) j hj

/-- Prepending an overlapping block `u₁` to `projHigherBlockChain hk u₂ U` prepends `u₁ 0`. -/
theorem projHigherBlockChain_cons_of_overlap {A : Type*} {k : ℕ} (hk : 0 < k)
    {u₁ u₂ : Fin k → A} (hov : BlockOverlap u₁ u₂) (U : List (Fin k → A)) :
    projHigherBlockChain hk u₁ (u₂ :: U) =
      u₁ ⟨0, hk⟩ :: projHigherBlockChain hk u₂ U := by
  dsimp only [projHigherBlockChain]
  rw [List.map_cons, ← List.singleton_append, ← List.append_assoc, ← List.cons_append]
  congr 1
  refine List.ext_getElem (by simp) fun idx h₁ _ ↦ ?_
  cases idx with
  | zero =>
    rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hk),
      List.getElem_ofFn, List.getElem_cons_zero]
  | succ j =>
    by_cases hjlt : j + 1 < k
    · rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hjlt),
        List.getElem_ofFn, List.getElem_cons_succ, List.getElem_ofFn]
      exact hov j hjlt
    · have hj_eq : j + 1 = k := by
        simp only [List.length_append, List.length_ofFn, List.length_singleton] at h₁
        omega
      have hge : (List.ofFn u₁).length ≤ j + 1 := by simp only [List.length_ofFn]; omega
      rw [List.getElem_append_right hge, List.getElem_cons_succ]
      simp only [List.length_ofFn]
      have hj_zero : j + 1 - k = 0 := by omega
      simp only [hj_zero, List.getElem_cons_zero, List.getElem_ofFn]
      congr 1
      ext
      dsimp
      omega

/-- Coordinate formula for an entry in an overlap-consistent list of `k`-blocks. -/
theorem validHigherBlockList_getElem_eq {A : Type*} {k : ℕ} (hk : 0 < k)
    {u : Fin k → A} {U : List (Fin k → A)} (hval : ValidHigherBlockList (u :: U)) :
    ∀ (t : ℕ) (ht : t < (u :: U).length) (r : ℕ) (hr : r < k),
      ((u :: U)[t]'ht) ⟨r, hr⟩ =
        (projHigherBlockChain hk u U)[t + r]'(by
          simp only [projHigherBlockChain, List.length_append, List.length_ofFn,
            List.length_map]
          simp only [List.length_cons] at ht
          omega) := by
  intro t
  induction t with
  | zero =>
    intro _ r hr
    simp only [List.getElem_cons_zero, zero_add, projHigherBlockChain]
    rw [List.getElem_append_left (by simp [hr]), List.getElem_ofFn]
  | succ t ih =>
    intro ht r hr
    by_cases hr1 : r + 1 < k
    · have hov := hval t (by simp at ht ⊢; omega) r hr1
      rw [← hov, ih (Nat.lt_of_succ_lt ht) (r + 1) hr1]
      congr 1
      omega
    · obtain rfl : r = k - 1 := by omega
      have hlen : (List.ofFn u).length = k := List.length_ofFn
      have hge : (List.ofFn u).length ≤ (t + 1) + (k - 1) := by omega
      have hidx : (t + 1) + (k - 1) - (List.ofFn u).length = t := by omega
      have htU : t < U.length := by simp only [List.length_cons] at ht; omega
      have hi' : (t + 1) + (k - 1) <
          (List.ofFn u ++ U.map (fun b ↦ b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)).length := by
        simp only [List.length_append, List.length_ofFn, List.length_map]
        omega
      have h_eq_get :
          (projHigherBlockChain hk u U)[(t + 1) + (k - 1)]'(by
            simp only [projHigherBlockChain, List.length_append, List.length_ofFn,
              List.length_map]
            simp only [List.length_cons] at ht
            omega) =
          (List.ofFn u ++ U.map (fun b ↦ b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩))[
            (t + 1) + (k - 1)]'hi' := rfl
      have hget_idx : ∀ (a b : ℕ) (ha : a < U.length) (hb : b < U.length),
          a = b → U[a]'ha = U[b]'hb := fun _ _ _ _ hab ↦ by subst hab; rfl
      have h_rhs :
          (projHigherBlockChain hk u U)[(t + 1) + (k - 1)]'(by
            simp only [projHigherBlockChain, List.length_append, List.length_ofFn,
              List.length_map]
            simp only [List.length_cons] at ht
            omega) =
          (U[t]'htU) ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
        rw [h_eq_get, List.getElem_append_right hge, List.getElem_map]
        exact congrFun (hget_idx _ _ _ htU hidx) _
      rw [h_rhs]
      rfl

/-- Word measure formula on `Y.twoSidedHigherBlock hk` for an overlap-consistent block chain
`u :: U`. -/
theorem wordMeasure_twoSidedHigherBlock_cons_of_valid {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (Y : Subshift A ℤ) (ν : Measure Y) {k : ℕ} (hk : 0 < k)
    {u : Fin k → A} {U : List (Fin k → A)} (hval : ValidHigherBlockList (u :: U)) :
    wordMeasure (ν.map (Y.twoSidedHigherBlockHomeomorph hk)) (u :: U) =
      wordMeasure ν (projHigherBlockChain hk u U) := by
  let X_k := Y.twoSidedHigherBlock hk
  let γ_k := Y.twoSidedHigherBlockHomeomorph hk
  rw [wordMeasure_def, measureReal_def,
    Measure.map_apply γ_k.continuous.measurable (measurableSet_subshiftCylinder X_k (u :: U)),
    ← measureReal_def, wordMeasure_def]
  congr 1
  ext x
  simp only [Set.mem_preimage, mem_subshiftCylinder_iff, mem_fullCylinder_iff]
  constructor
  · intro hx i hi
    by_cases hik : i < k
    · simp only [projHigherBlockChain]
      rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact hik),
        List.getElem_ofFn]
      have h0 := congrFun (hx 0 (by simp)) ⟨i, hik⟩
      simpa [γ_k] using h0
    · have hik_ge : k ≤ i := by omega
      have hge : (List.ofFn u).length ≤ i := by simp only [List.length_ofFn]; exact hik_ge
      have ht_lt : i - k < U.length := by
        simp only [projHigherBlockChain, List.length_append, List.length_ofFn,
          List.length_map] at hi
        omega
      have hstep := congrFun (hx (i - k + 1) (by simp; omega))
        ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
      simp only [List.getElem_cons_succ, γ_k, Subshift.coe_twoSidedHigherBlockHomeomorph_apply,
        twoSidedHigherBlockMap_apply] at hstep
      have hcast : (((i - k + 1 : ℕ) : ℤ) + ((k - 1 : ℕ) : ℤ)) = (i : ℤ) := by omega
      rw [hcast] at hstep
      have hi' : i <
          (List.ofFn u ++ U.map (fun b ↦ b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)).length := by
        simpa only [projHigherBlockChain] using hi
      have h_eq_get : (projHigherBlockChain hk u U)[i]'hi =
          (List.ofFn u ++ U.map (fun b ↦ b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩))[i]'hi' := rfl
      have hget_idx : ∀ (a b : ℕ) (ha : a < U.length) (hb : b < U.length),
          a = b → U[a]'ha = U[b]'hb := fun _ _ _ _ hab ↦ by subst hab; rfl
      have h_rhs :
          (projHigherBlockChain hk u U)[i]'hi =
            (U[i - k]'ht_lt) ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
        rw [h_eq_get, List.getElem_append_right hge, List.getElem_map]
        exact congrFun (hget_idx _ _ _ ht_lt (by simp only [List.length_ofFn])) _
      rw [h_rhs]
      exact hstep
  · intro hx t ht
    funext j
    rw [validHigherBlockList_getElem_eq hk hval t ht j.1 j.2]
    have hidx : (t : ℤ) + (j.1 : ℤ) = ((t + j.1 : ℕ) : ℤ) := by omega
    simp only [γ_k, Subshift.coe_twoSidedHigherBlockHomeomorph_apply, twoSidedHigherBlockMap_apply]
    rw [hidx]
    exact hx (t + j.1) (by
      simp only [projHigherBlockChain, List.length_append, List.length_ofFn, List.length_map]
      simp only [List.length_cons] at ht
      omega)

/-- Word measure on `Y.twoSidedHigherBlock hk` vanishes for any invalid block chain `u :: U`. -/
theorem wordMeasure_twoSidedHigherBlock_cons_of_not_valid {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (Y : Subshift A ℤ) (ν : Measure Y) {k : ℕ} (hk : 0 < k)
    {u : Fin k → A} {U : List (Fin k → A)} (hnval : ¬ ValidHigherBlockList (u :: U)) :
    wordMeasure (ν.map (Y.twoSidedHigherBlockHomeomorph hk)) (u :: U) = 0 := by
  let X_k := Y.twoSidedHigherBlock hk
  let γ_k := Y.twoSidedHigherBlockHomeomorph hk
  have hemp : γ_k ⁻¹' subshiftCylinder X_k (u :: U) = ∅ := by
    ext x
    simp only [Set.mem_preimage, mem_subshiftCylinder_iff, mem_fullCylinder_iff,
      Set.mem_empty_iff_false, iff_false]
    intro hx
    apply hnval
    intro t ht j hj
    have h1 := congrFun (hx t (Nat.lt_of_succ_lt ht)) ⟨j + 1, hj⟩
    have h2 := congrFun (hx (t + 1) ht) ⟨j, Nat.lt_of_succ_lt hj⟩
    simp only [γ_k, Subshift.coe_twoSidedHigherBlockHomeomorph_apply,
      twoSidedHigherBlockMap_apply] at h1 h2
    have hcast : (t : ℤ) + ((j + 1 : ℕ) : ℤ) = ((t + 1 : ℕ) : ℤ) + (j : ℤ) := by omega
    rw [← h1, ← h2, hcast]
  rw [wordMeasure_def, measureReal_def,
    Measure.map_apply γ_k.continuous.measurable (measurableSet_subshiftCylinder X_k (u :: U)),
    hemp]
  simp

/-- Word measure formula on `Y.twoSidedHigherBlock hk` for any non-empty word `u :: U` and any
subshift `Y : Subshift A ℤ` and measure `ν : Measure Y`. -/
theorem wordMeasure_twoSidedHigherBlock_cons {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [DecidableEq A]
    (Y : Subshift A ℤ) (ν : Measure Y) {k : ℕ} (hk : 0 < k)
    (u : Fin k → A) (U : List (Fin k → A)) :
    wordMeasure (ν.map (Y.twoSidedHigherBlockHomeomorph hk)) (u :: U) =
      if ValidHigherBlockList (u :: U) then wordMeasure ν (projHigherBlockChain hk u U) else 0 := by
  by_cases hval : ValidHigherBlockList (u :: U)
  · simp [hval, wordMeasure_twoSidedHigherBlock_cons_of_valid Y ν hk hval]
  · simp [hval, wordMeasure_twoSidedHigherBlock_cons_of_not_valid Y ν hk hval]

end HigherBlockChains

/-! ### 3. Higher-Block Markov Linear Representations -/

section HigherBlockMarkovRep

/-- Consistency predicate on a length-`w.length` sequence `c` of `k`-blocks whose final
coordinates spell `w`, whose consecutive blocks overlap, and whose final block (when `w` is
non-empty) equals `u`. -/
def IsHigherBlockChainFor {A : Type*} {k : ℕ} (hk : 0 < k) (w : List A)
    (u : Fin k → A) (c : Fin w.length → Fin k → A) : Prop :=
  (∀ (t : ℕ) (ht : t < w.length), c ⟨t, ht⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = w[t]) ∧
    (∀ (t : ℕ) (ht : t + 1 < w.length),
      BlockOverlap (c ⟨t, Nat.lt_of_succ_lt ht⟩) (c ⟨t + 1, ht⟩)) ∧
    (∀ hw : 0 < w.length, c ⟨w.length - 1, Nat.sub_lt hw Nat.one_pos⟩ = u)

/-- Definitional expansion of `IsHigherBlockChainFor`. -/
theorem isHigherBlockChainFor_def {A : Type*} {k : ℕ} (hk : 0 < k) (w : List A)
    (u : Fin k → A) (c : Fin w.length → Fin k → A) :
    IsHigherBlockChainFor hk w u c =
      ((∀ (t : ℕ) (ht : t < w.length), c ⟨t, ht⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = w[t]) ∧
        (∀ (t : ℕ) (ht : t + 1 < w.length),
          BlockOverlap (c ⟨t, Nat.lt_of_succ_lt ht⟩) (c ⟨t + 1, ht⟩)) ∧
        (∀ hw : 0 < w.length, c ⟨w.length - 1, Nat.sub_lt hw Nat.one_pos⟩ = u)) := rfl

/-- Characterization of `IsHigherBlockChainFor`. -/
theorem isHigherBlockChainFor_iff {A : Type*} {k : ℕ} {hk : 0 < k} {w : List A}
    {u : Fin k → A} {c : Fin w.length → Fin k → A} :
    IsHigherBlockChainFor hk w u c ↔
      ((∀ (t : ℕ) (ht : t < w.length), c ⟨t, ht⟩ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = w[t]) ∧
        (∀ (t : ℕ) (ht : t + 1 < w.length),
          BlockOverlap (c ⟨t, Nat.lt_of_succ_lt ht⟩) (c ⟨t + 1, ht⟩)) ∧
        (∀ hw : 0 < w.length, c ⟨w.length - 1, Nat.sub_lt hw Nat.one_pos⟩ = u)) := Iff.rfl

/-- Decidability of `IsHigherBlockChainFor` when `A` has decidable equality. -/
instance instDecidableIsHigherBlockChainFor {A : Type*} [DecidableEq A] {k : ℕ}
    (hk : 0 < k) (w : List A) (u : Fin k → A) (c : Fin w.length → Fin k → A) :
    Decidable (IsHigherBlockChainFor hk w u c) :=
  decidable_of_iff
    ((∀ t : Fin w.length, c t ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = w[t.1]) ∧
      (∀ t : Fin w.length, if ht : t.1 + 1 < w.length then
        BlockOverlap (c t) (c ⟨t.1 + 1, ht⟩) else True) ∧
      (if hw : 0 < w.length then c ⟨w.length - 1, Nat.sub_lt hw Nat.one_pos⟩ = u else True))
    { mp := fun h ↦
        ⟨fun t ht ↦ h.1 ⟨t, ht⟩,
         fun t ht ↦ by
           have ht' := h.2.1 ⟨t, Nat.lt_of_succ_lt ht⟩
           simp only [ht, ↓reduceDIte] at ht'
           exact ht',
         fun hw ↦ by
           have hw' := h.2.2
           simp only [hw, ↓reduceDIte] at hw'
           exact hw'⟩
      mpr := fun h ↦
        ⟨fun t ↦ h.1 t.1 t.2,
         fun t ↦ by
           by_cases ht : t.1 + 1 < w.length
           · simp only [ht, ↓reduceDIte]
             exact h.2.1 t.1 ht
           · simp [ht],
         by
           by_cases hw : 0 < w.length
           · simp [hw, h.2.2 hw]
           · simp [hw]⟩ }

/-- Linear representation of dimension `|A^k|` associated with a Markov pair `(v, M)` on
`Fin k → A` (`k > 0`). -/
def higherBlockMarkovRep {A : Type*} [Fintype A] [DecidableEq A] {k : ℕ} (hk : 0 < k)
    (v : (Fin k → A) → ℝ) (M : Matrix (Fin k → A) (Fin k → A) ℝ) :
    TauCeti.LinearRepresentation A (Fin (Fintype.card (Fin k → A))) ℝ :=
  let B' := Fin k → A
  let e : Fin (Fintype.card B') ≃ B' := (Fintype.equivFin B').symm
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  { init := fun i ↦ v (e i)
    transition := fun a ↦ Matrix.of fun i j ↦
      if e j lastIdx = a ∧ BlockOverlap (e i) (e j) then M (e i) (e j) else 0
    final := fun _ ↦ 1 }

/-- Definitional expansion of `higherBlockMarkovRep`. -/
theorem higherBlockMarkovRep_def {A : Type*} [Fintype A] [DecidableEq A] {k : ℕ} (hk : 0 < k)
    (v : (Fin k → A) → ℝ) (M : Matrix (Fin k → A) (Fin k → A) ℝ) :
    higherBlockMarkovRep hk v M =
      let B' := Fin k → A
      let e : Fin (Fintype.card B') ≃ B' := (Fintype.equivFin B').symm
      let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
      { init := fun i ↦ v (e i)
        transition := fun a ↦ Matrix.of fun i j ↦
          if e j lastIdx = a ∧ BlockOverlap (e i) (e j) then M (e i) (e j) else 0
        final := fun _ ↦ 1 } := rfl

/-- Initial vector entry of `higherBlockMarkovRep hk v M`. -/
@[simp]
theorem higherBlockMarkovRep_init {A : Type*} [Fintype A] [DecidableEq A] {k : ℕ} (hk : 0 < k)
    (v : (Fin k → A) → ℝ) (M : Matrix (Fin k → A) (Fin k → A) ℝ)
    (i : Fin (Fintype.card (Fin k → A))) :
    (higherBlockMarkovRep hk v M).init i = v ((Fintype.equivFin (Fin k → A)).symm i) := rfl

/-- Final vector entry of `higherBlockMarkovRep hk v M`. -/
@[simp]
theorem higherBlockMarkovRep_final {A : Type*} [Fintype A] [DecidableEq A] {k : ℕ} (hk : 0 < k)
    (v : (Fin k → A) → ℝ) (M : Matrix (Fin k → A) (Fin k → A) ℝ)
    (j : Fin (Fintype.card (Fin k → A))) :
    (higherBlockMarkovRep hk v M).final j = 1 := rfl

/-- Entrywise evaluation of `(higherBlockMarkovRep hk v M).transition`. -/
theorem higherBlockMarkovRep_phi_apply {A : Type*} [Fintype A] [DecidableEq A]
    {k : ℕ} (hk : 0 < k) (v : (Fin k → A) → ℝ) (M : Matrix (Fin k → A) (Fin k → A) ℝ)
    (a : A) (i j : Fin (Fintype.card (Fin k → A))) :
    (higherBlockMarkovRep hk v M).transition a i j =
      if (Fintype.equivFin (Fin k → A)).symm j ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ = a ∧
          BlockOverlap ((Fintype.equivFin (Fin k → A)).symm i)
            ((Fintype.equivFin (Fin k → A)).symm j)
      then M ((Fintype.equivFin (Fin k → A)).symm i) ((Fintype.equivFin (Fin k → A)).symm j)
      else 0 := by
  dsimp only [higherBlockMarkovRep, Matrix.of_apply]

/-- Row-vector action of `higherBlockMarkovRep hk v M` for non-empty words `w`. -/
theorem higherBlockMarkovRep_rowAction {A : Type*} [Fintype A] [DecidableEq A]
    {k : ℕ} (hk : 0 < k)
    (v : (Fin k → A) → ℝ) (M : Matrix (Fin k → A) (Fin k → A) ℝ)
    (hp : IsMarkovPairUnrestricted v M)
    (hnonov : ∀ u u' : Fin k → A, ¬ BlockOverlap u u' → v u * M u u' = 0)
    {w : List A} (hw : 0 < w.length) (j : Fin (Fintype.card (Fin k → A))) :
    (higherBlockMarkovRep hk v M).evalVec w j =
      ∑ c : Fin w.length → Fin k → A,
        if IsHigherBlockChainFor hk w ((Fintype.equivFin (Fin k → A)).symm j) c
        then markovWordFun v M (List.ofFn c) else 0 := by
  let B' := Fin k → A
  let e : Fin (Fintype.card B') ≃ B' := (Fintype.equivFin B').symm
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let rep := higherBlockMarkovRep hk v M
  change rep.evalVec w j = _
  induction w using List.reverseRecOn generalizing j with
  | nil => simp at hw
  | append_singleton w' a ih =>
    rw [evalVec_append_vecMul, TauCeti.LinearRepresentation.matrixWord_singleton]
    have hphi_apply : ∀ (i j : Fin (Fintype.card B')),
        rep.transition a i j =
          if e j lastIdx = a ∧ BlockOverlap (e i) (e j) then M (e i) (e j) else 0 :=
      fun i j ↦ higherBlockMarkovRep_phi_apply hk v M a i j
    simp only [Matrix.vecMul, dotProduct, hphi_apply, mul_ite, mul_zero]
    cases w' with
    | nil =>
      have hlam_eq : ∀ i : Fin (Fintype.card B'), rep.evalVec [] i = v (e i) := fun i ↦ by
        rw [TauCeti.LinearRepresentation.evalVec_nil, higherBlockMarkovRep_init]
      simp_rw [hlam_eq]
      let c₀ : Fin ([] ++ [a]).length → B' := fun _ ↦ e j
      have hsum_single :
          (∑ c : Fin ([] ++ [a]).length → B',
            if IsHigherBlockChainFor hk ([] ++ [a]) (e j) c
            then markovWordFun v M (List.ofFn c) else 0) =
            if e j lastIdx = a then v (e j) else 0 := by
        rw [Finset.sum_eq_single c₀]
        · have hcond_iff : IsHigherBlockChainFor hk ([] ++ [a]) (e j) c₀ ↔ e j lastIdx = a := by
            refine ⟨fun h ↦ h.1 0 (by simp), fun h ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun _ ↦ rfl⟩⟩
            · obtain rfl : t = 0 := by simp at ht; omega
              simpa [c₀] using h
            · simp at ht
          have heq_list : List.ofFn c₀ = [e j] := List.ext_getElem (by simp) fun _ _ _ ↦ by
            simp [c₀]
          have hmw : markovWordFun v M (List.ofFn c₀) = v (e j) := by
            rw [heq_list, markovWordFun_cons, markovTransitionProd_nil, mul_one]
          split_ifs with h1 h2 h2
          · exact hmw
          · exact absurd (hcond_iff.mp h1) h2
          · exact absurd (hcond_iff.mpr h2) h1
          · rfl
        · intro c _ hc
          refine ite_eq_right_iff.mpr fun hcond ↦ False.elim (hc ?_)
          funext idx
          have hidx0 : idx = ⟨0, by simp⟩ :=
            Fin.ext (Nat.lt_one_iff.mp (by simp))
          rw [hidx0]
          exact hcond.2.2 hw
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsum_single]
      by_cases hja : e j lastIdx = a
      · have hdrop : ∀ i : Fin (Fintype.card B'),
            (if e j lastIdx = a ∧ BlockOverlap (e i) (e j)
             then v (e i) * M (e i) (e j) else 0) = v (e i) * M (e i) (e j) := fun i ↦ by
          split_ifs with h
          · rfl
          · exact (hnonov (e i) (e j) (fun hov ↦ h ⟨hja, hov⟩)).symm
        simp_rw [hdrop]
        simp only [hja, ↓reduceIte]
        rw [e.sum_comp (fun u ↦ v u * M u (e j))]
        simpa [Matrix.vecMul, dotProduct] using congrFun hp.stationary (e j)
      · have hzero : ∀ i : Fin (Fintype.card B'),
            (if e j lastIdx = a ∧ BlockOverlap (e i) (e j)
             then v (e i) * M (e i) (e j) else 0) = 0 := fun i ↦ by
          split_ifs with h
          · exact absurd h.1 hja
          · rfl
        simp_rw [hzero, Finset.sum_const_zero]
        simp [hja]
    | cons b bs =>
      let w₁ := b :: bs
      have hw₁ : 0 < w₁.length := by simp [w₁]
      rw [Finset.sum_congr rfl fun i _ ↦ by rw [ih hw₁ i]]
      by_cases hja : e j lastIdx = a
      · have hpull : ∀ i : Fin (Fintype.card B'),
            (if e j lastIdx = a ∧ BlockOverlap (e i) (e j) then
              (∑ c : Fin w₁.length → B',
                if IsHigherBlockChainFor hk w₁ (e i) c
                then markovWordFun v M (List.ofFn c) else 0) * M (e i) (e j)
            else 0) =
            ∑ c : Fin w₁.length → B',
              if e j lastIdx = a ∧ BlockOverlap (e i) (e j) then
                (if IsHigherBlockChainFor hk w₁ (e i) c
                then markovWordFun v M (List.ofFn c) else 0) * M (e i) (e j)
              else 0 := fun i ↦ by
          split_ifs
          · rw [Finset.sum_mul]
          · simp
        have hswap :
            (∑ i : Fin (Fintype.card B'),
              if e j lastIdx = a ∧ BlockOverlap (e i) (e j) then
                (∑ c : Fin w₁.length → B',
                  if IsHigherBlockChainFor hk w₁ (e i) c
                  then markovWordFun v M (List.ofFn c) else 0) * M (e i) (e j)
              else 0) =
            ∑ c : Fin w₁.length → B',
              if IsHigherBlockChainFor hk w₁
                  (c ⟨w₁.length - 1, Nat.sub_lt hw₁ Nat.one_pos⟩) c ∧
                  BlockOverlap (c ⟨w₁.length - 1, Nat.sub_lt hw₁ Nat.one_pos⟩) (e j)
              then markovWordFun v M (List.ofFn c ++ [e j]) else 0 := by
          rw [Finset.sum_congr rfl fun i _ ↦ hpull i, Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          let i₀ : Fin (Fintype.card B') := e.symm (c ⟨w₁.length - 1, Nat.sub_lt hw₁ Nat.one_pos⟩)
          rw [Finset.sum_eq_single i₀]
          · have hlast_eq : e i₀ = c ⟨w₁.length - 1, Nat.sub_lt hw₁ Nat.one_pos⟩ :=
              e.apply_symm_apply _
            have hrw :
                (if e j lastIdx = a ∧ BlockOverlap (e i₀) (e j) then
                  (if IsHigherBlockChainFor hk w₁ (e i₀) c
                  then markovWordFun v M (List.ofFn c) else 0) * M (e i₀) (e j)
                else 0) =
                if IsHigherBlockChainFor hk w₁
                    (c ⟨w₁.length - 1, Nat.sub_lt hw₁ Nat.one_pos⟩) c ∧
                    BlockOverlap (c ⟨w₁.length - 1, Nat.sub_lt hw₁ Nat.one_pos⟩) (e j)
                then markovWordFun v M (List.ofFn c) *
                  M (c ⟨w₁.length - 1, Nat.sub_lt hw₁ Nat.one_pos⟩) (e j)
                else 0 := by
              rw [hlast_eq]
              by_cases hov : BlockOverlap (c ⟨w₁.length - 1, Nat.sub_lt hw₁ Nat.one_pos⟩) (e j)
              · by_cases hch :
                    IsHigherBlockChainFor hk w₁ (c ⟨w₁.length - 1, Nat.sub_lt hw₁ Nat.one_pos⟩) c
                · simp only [hja, hov, hch, and_self, ↓reduceIte]
                · simp only [hja, hov, hch, and_self, false_and, ↓reduceIte, zero_mul]
              · simp only [hja, hov, and_false, ↓reduceIte]
            rw [hrw]
            split_ifs with hc
            · rw [markovWordFun_append_singleton]
              cases hEq : List.ofFn c with
              | nil =>
                have h0 := congrArg List.length hEq
                simp [w₁] at h0
              | cons u₀ us =>
                have hlast_c : (u₀ :: us).getLastD u₀ =
                    c ⟨w₁.length - 1, Nat.sub_lt hw₁ Nat.one_pos⟩ := by
                  rw [getLastD_eq_getLast_of_pos (u₀ :: us) u₀ (by simp)]
                  simp only [← hEq, List.length_ofFn, List.getElem_ofFn]
                dsimp only
                rw [hlast_c]
            · rfl
          · intro i _ hi
            have hne : c ⟨w₁.length - 1, Nat.sub_lt hw₁ Nat.one_pos⟩ ≠ e i :=
              fun heq ↦ hi (e.symm_apply_eq.mpr heq).symm
            have hnot : ¬ IsHigherBlockChainFor hk w₁ (e i) c := fun hc ↦ hne (hc.2.2 hw₁)
            simp [hnot]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hswap]
        let extendC : (Fin w₁.length → B') → (Fin (w₁ ++ [a]).length → B') := fun c idx ↦
          if hlt : idx.1 < w₁.length then c ⟨idx.1, hlt⟩ else e j
        have hext_inj : Function.Injective extendC := by
          intro c₁ c₂ heq
          funext idx
          have h1 := congrFun heq ⟨idx.1, by simp⟩
          simpa [extendC, idx.2] using h1
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image extendC))]
        · rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ hext_inj h)]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hlist_eq : List.ofFn (extendC c) = List.ofFn c ++ [e j] := by
            refine List.ext_getElem (by simp) fun idx h₁ _ ↦ ?_
            by_cases hlt : idx < w₁.length
            · rw [List.getElem_ofFn,
                List.getElem_append_left (by simp only [List.length_ofFn]; exact hlt),
                List.getElem_ofFn]
              dsimp only [extendC]
              rw [dite_eq_left hlt]
            · obtain rfl : idx = w₁.length := by
                simp only [List.length_ofFn] at h₁
                simp [w₁] at h₁ hlt ⊢
                omega
              rw [List.getElem_ofFn,
                List.getElem_append_right (by simp only [List.length_ofFn]; exact le_rfl)]
              simp [extendC]
          have hlast_ext :
              extendC c ⟨(w₁ ++ [a]).length - 1, Nat.sub_lt (by simp) Nat.one_pos⟩ = e j := by
            have hnot : ¬ ((w₁ ++ [a]).length - 1 < w₁.length) := by simp
            dsimp only [extendC]
            rw [dite_eq_right hnot]
          have hcond_iff :
              (IsHigherBlockChainFor hk w₁ (c ⟨w₁.length - 1, Nat.sub_lt hw₁ Nat.one_pos⟩) c ∧
                BlockOverlap (c ⟨w₁.length - 1, Nat.sub_lt hw₁ Nat.one_pos⟩) (e j)) ↔
              IsHigherBlockChainFor hk (w₁ ++ [a]) (e j) (extendC c) := by
            constructor
            · rintro ⟨⟨hc1, hc2, _⟩, hc3⟩
              refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun _ ↦ hlast_ext⟩
              · by_cases hlt : t < w₁.length
                · simp only [extendC, hlt, ↓reduceDIte, List.getElem_append_left hlt]
                  exact hc1 t hlt
                · obtain rfl : t = w₁.length := by simp at ht; omega
                  simp only [extendC, lt_irrefl, ↓reduceDIte,
                    List.getElem_append_right (le_refl w₁.length), Nat.sub_self,
                    List.getElem_singleton]
                  exact hja
              · by_cases hlt1 : t + 1 < w₁.length
                · simp only [extendC, Nat.lt_of_succ_lt hlt1, hlt1, ↓reduceDIte]
                  exact hc2 t hlt1
                · obtain rfl : t = w₁.length - 1 := by simp at ht; omega
                  have hlt0 : w₁.length - 1 < w₁.length := Nat.sub_lt hw₁ Nat.one_pos
                  have hnot : ¬ (w₁.length - 1 + 1 < w₁.length) := by omega
                  simp only [extendC, hlt0, hnot, ↓reduceDIte]
                  exact hc3
            · rintro ⟨he1, he2, _⟩
              refine ⟨⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun _ ↦ rfl⟩, ?_⟩
              · have h1 := he1 t (by simp; omega)
                simp only [extendC, ht, ↓reduceDIte, List.getElem_append_left ht] at h1
                exact h1
              · have h2 := he2 t (by simp; omega)
                simp only [extendC, ht, Nat.lt_of_succ_lt ht, ↓reduceDIte] at h2
                exact h2
              · have h3 := he2 (w₁.length - 1) (by simp; omega)
                have hlt0 : w₁.length - 1 < w₁.length := Nat.sub_lt hw₁ Nat.one_pos
                have hnot : ¬ (w₁.length - 1 + 1 < w₁.length) := by omega
                simp only [extendC, hlt0, hnot, ↓reduceDIte] at h3
                exact h3
          split_ifs with h1 h2 h2
          · rw [hlist_eq]
          · exact absurd (hcond_iff.mp h1) h2
          · exact absurd (hcond_iff.mpr h2) h1
          · rfl
        · intro c' _ hnot
          refine ite_eq_right_iff.mpr fun hcond ↦ False.elim (hnot ?_)
          refine Finset.mem_image.mpr ⟨fun i : Fin w₁.length ↦ c' ⟨i.1, by simp⟩,
            Finset.mem_univ _, ?_⟩
          funext idx
          by_cases hlt : idx.1 < w₁.length
          · simp [extendC, hlt]
          · obtain rfl : idx = ⟨(w₁ ++ [a]).length - 1, Nat.sub_lt (by simp) Nat.one_pos⟩ := by
              apply Fin.ext
              have := idx.2
              simp at this ⊢
              omega
            have hnot' : ¬ ((w₁ ++ [a]).length - 1 < w₁.length) := by simp
            dsimp only [extendC]
            rw [dite_eq_right hnot']
            exact (hcond.2.2 hw).symm
      · have hzero : ∀ i : Fin (Fintype.card B'),
            (if e j lastIdx = a ∧ BlockOverlap (e i) (e j) then
              (∑ c : Fin w₁.length → B',
                if IsHigherBlockChainFor hk w₁ (e i) c
                then markovWordFun v M (List.ofFn c) else 0) * M (e i) (e j)
            else 0) = 0 := fun i ↦ by
          split_ifs with h
          · exact absurd h.1 hja
          · rfl
        rw [Finset.sum_congr rfl fun i _ ↦ hzero i, Finset.sum_const_zero]
        symm
        refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr fun hcond ↦ ?_
        exfalso
        apply hja
        have h1 := hcond.1 ((w₁ ++ [a]).length - 1) (Nat.sub_lt (by simp) Nat.one_pos)
        rw [hcond.2.2 hw] at h1
        exact h1.trans (by simp [w₁])

/-- Properties of `higherBlockMarkovRep` for an arbitrary subshift `Y : Subshift A ℤ` and
shift-invariant measure `ν : Measure Y`: it computes `wordMeasure ν` and assigns rank `≤ 1` to
every word `w` of length `k`. -/
theorem higherBlockMarkovRep_properties {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Fintype A] [DecidableEq A]
    {Y : Subshift A ℤ} {ν : Measure Y} (hν_inv : IsShiftInvariantMeasure Y ν)
    {k : ℕ} (hk : 0 < k)
    {v : (Fin k → A) → ℝ} {M : Matrix (Fin k → A) (Fin k → A) ℝ}
    (hp : IsMarkovPairUnrestricted v M)
    (hM_word : ∀ u : List (Fin k → A),
      wordMeasure (ν.map (Y.twoSidedHigherBlockHomeomorph hk)) u = markovWordFun v M u) :
    let rep := higherBlockMarkovRep hk v M
    (∀ w : List A, rep.eval w = wordMeasure ν w) ∧
      (∀ w : List A, w.length = k → (rep.matrixWord w).rank ≤ 1) := by
  classical
  have : SecondCountableTopology A := Finite.toSecondCountableTopology
  intro rep
  let B' := Fin k → A
  let m := Fintype.card B'
  let e : Fin m ≃ B' := (Fintype.equivFin B').symm
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let X_k := Y.twoSidedHigherBlock hk
  let γ_k := Y.twoSidedHigherBlockHomeomorph hk
  let ν_k : Measure X_k := ν.map γ_k
  have : IsProbabilityMeasure ν := hν_inv.isProbability
  have : IsProbabilityMeasure ν_k :=
    ⟨by
      rw [Measure.map_apply γ_k.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ⟩
  have hnonov : ∀ u u' : B', ¬ BlockOverlap u u' → v u * M u u' = 0 := by
    intro u u' hno
    have hm : markovWordFun v M [u, u'] = v u * M u u' := by
      simp [markovWordFun_cons, markovTransitionProd_cons]
    rw [← hm, ← hM_word [u, u']]
    exact wordMeasure_twoSidedHigherBlock_cons_of_not_valid Y ν hk
      fun hv ↦ hno fun j hj ↦ hv 0 (by simp) j hj
  refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
  · cases w with
    | nil =>
      rw [TauCeti.LinearRepresentation.eval_nil]
      simp only [dotProduct]
      have hterm_nil : ∀ i : Fin m, rep.init i * rep.final i = v (e i) := fun i ↦ by
        rw [higherBlockMarkovRep_init, higherBlockMarkovRep_final, mul_one]
      simp_rw [hterm_nil]
      rw [e.sum_comp v, hp.probDist.sum_eq_one, wordMeasure_nil hν_inv]
    | cons a w' =>
      let w := a :: w'
      have hw_pos : 0 < w.length := by simp [w]
      rw [TauCeti.LinearRepresentation.eval_def]
      simp only [dotProduct]
      have hgam1 : ∀ j : Fin m, rep.evalVec w j * rep.final j = rep.evalVec w j := fun j ↦ by
        rw [higherBlockMarkovRep_final, mul_one]
      rw [Finset.sum_congr rfl fun j _ ↦ hgam1 j]
      rw [Finset.sum_congr rfl fun j _ ↦
        higherBlockMarkovRep_rowAction hk v M hp hnonov hw_pos j]
      rw [Finset.sum_comm]
      have hcollapse_j :
          ∑ c : Fin w.length → B', ∑ j : Fin m,
            (if IsHigherBlockChainFor hk w (e j) c
             then markovWordFun v M (List.ofFn c) else 0) =
          ∑ c : Fin w.length → B',
            if IsHigherBlockChainFor hk w (c ⟨w.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩) c
            then markovWordFun v M (List.ofFn c) else 0 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        let j₀ : Fin m := e.symm (c ⟨w.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩)
        rw [Finset.sum_eq_single j₀]
        · rw [e.apply_symm_apply]
        · intro j _ hj
          have hne : c ⟨w.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩ ≠ e j :=
            fun heq ↦ hj (e.symm_apply_eq.mpr heq).symm
          have hnot : ¬ IsHigherBlockChainFor hk w (e j) c := fun hc ↦ hne (hc.2.2 hw_pos)
          simp [hnot]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hcollapse_j]
      have hdrop_ov : ∀ c : Fin w.length → B',
          (if IsHigherBlockChainFor hk w (c ⟨w.length - 1, Nat.sub_lt hw_pos Nat.one_pos⟩) c
           then markovWordFun v M (List.ofFn c) else 0) =
          if ∀ t : Fin w.length, c t lastIdx = w[t.1]
          then wordMeasure ν_k (List.ofFn c) else 0 := by
        intro c
        rw [← hM_word (List.ofFn c)]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (fun t : Fin w.length ↦ h1.1 t.1 t.2) h2
        · symm
          let cTail : Fin w'.length → B' := fun i ↦ c ⟨i.1 + 1, by simp [w]⟩
          have hlist : List.ofFn c = c ⟨0, hw_pos⟩ :: List.ofFn cTail := by
            rw [List.ofFn_succ]
            rfl
          rw [hlist]
          exact wordMeasure_twoSidedHigherBlock_cons_of_not_valid Y ν hk fun hv ↦ by
            have hv' : ValidHigherBlockList (List.ofFn c) := hlist ▸ hv
            apply h1
            refine ⟨fun t ht ↦ h2 ⟨t, ht⟩, fun t ht j hj ↦ ?_, fun _ ↦ rfl⟩
            have hstep := hv' t (by simp [w] at ht ⊢; omega) j hj
            simpa [List.getElem_ofFn] using hstep
        · rfl
      simp_rw [hdrop_ov]
      let S_w : Finset (Fin w.length → B') :=
        Finset.univ.filter fun c ↦ ∀ t : Fin w.length, c t lastIdx = w[t.1]
      have hpre :
          γ_k ⁻¹' (⋃ c ∈ S_w, subshiftCylinder X_k (List.ofFn c)) =
            (Y.restrictShift ((k - 1 : ℕ) : ℤ)) ⁻¹' subshiftCylinder Y w := by
        ext x
        simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop, mem_subshiftCylinder_iff,
          mem_fullCylinder_iff, Subshift.coe_restrictShift, shift_apply, List.length_ofFn,
          List.getElem_ofFn, S_w, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c, hc_last, hxc⟩ t ht
          have hcast : ((k - 1 : ℕ) : ℤ) + (t : ℤ) = (t : ℤ) + (lastIdx.1 : ℤ) := by
            dsimp [lastIdx]; omega
          rw [hcast]
          have hxt := congrFun (hxc t ht) lastIdx
          simp only [γ_k, Subshift.coe_twoSidedHigherBlockHomeomorph_apply,
            twoSidedHigherBlockMap_apply] at hxt
          exact hxt.trans (hc_last ⟨t, ht⟩)
        · intro hx
          refine ⟨fun t : Fin w.length ↦ fun idx : Fin k ↦ x.1 ((t.1 : ℤ) + (idx.1 : ℤ)),
            fun t ↦ ?_, fun _ _ ↦ rfl⟩
          have hcast : ((k - 1 : ℕ) : ℤ) + (t.1 : ℤ) = (t.1 : ℤ) + (lastIdx.1 : ℤ) := by
            dsimp [lastIdx]; omega
          dsimp only
          rw [← hcast]
          exact hx t.1 t.2
      have hdisj : (S_w : Set (Fin w.length → B')).PairwiseDisjoint
          (fun c ↦ subshiftCylinder X_k (List.ofFn c)) := by
        intro c₁ _ c₂ _ hne
        change Disjoint (subshiftCylinder X_k (List.ofFn c₁)) (subshiftCylinder X_k (List.ofFn c₂))
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        apply hne
        funext t
        have h1 := hz₁ t.1 (by simp only [List.length_ofFn]; exact t.2)
        have h2 := hz₂ t.1 (by simp only [List.length_ofFn]; exact t.2)
        simp only [List.getElem_ofFn] at h1 h2
        exact h1.symm.trans h2
      have hmeas_union : MeasurableSet (⋃ c ∈ S_w, subshiftCylinder X_k (List.ofFn c)) :=
        Finset.measurableSet_biUnion S_w fun c _ ↦
          measurableSet_subshiftCylinder X_k (List.ofFn c)
      have hsum_cyl :
          ∑ c ∈ S_w, wordMeasure ν_k (List.ofFn c) =
            ν.real ((Y.restrictShift ((k - 1 : ℕ) : ℤ)) ⁻¹' subshiftCylinder Y w) := by
        simp_rw [wordMeasure_def]
        rw [← measureReal_biUnion_finset hdisj
          (fun c _ ↦ measurableSet_subshiftCylinder X_k (List.ofFn c)),
          measureReal_def, Measure.map_apply γ_k.continuous.measurable hmeas_union,
          ← measureReal_def, hpre]
      have hshift_eq := hν_inv.shift_invariant_nat (k - 1)
        (subshiftCylinder Y w) (measurableSet_subshiftCylinder Y w)
      simp only [S_w, Finset.sum_filter] at hsum_cyl
      rw [hsum_cyl, measureReal_def, hshift_eq, ← measureReal_def, wordMeasure_def]
  · let matchesSuffix : List A → B' → Prop := fun u u' ↦
      ∀ (t : ℕ) (ht : t < u.length), u' ⟨k - 1 - (u.length - 1 - t), by omega⟩ = u[t]
    have hcol_supp : ∀ (u : List A) (hu : u.length ≤ k) (i j : Fin m),
        ¬ matchesSuffix u (e j) → rep.matrixWord u i j = 0 := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        intro _ i j hno
        exact absurd (fun _ ht ↦ by simp at ht) hno
      | append_singleton u' a ih =>
        intro hu i j hno
        rw [TauCeti.LinearRepresentation.matrixWord_append,
          TauCeti.LinearRepresentation.matrixWord_singleton, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [higherBlockMarkovRep_phi_apply hk v M a r j]
        split_ifs with hstep
        · have hr_no : ¬ matchesSuffix u' (e r) := by
            intro hr_match
            apply hno
            intro t ht
            by_cases hlt : t < u'.length
            · have hov := hstep.2 (k - 1 - ((u' ++ [a]).length - 1 - t))
                (by simp at hu ⊢; omega)
              have hr_t := hr_match t hlt
              have hidx1 :
                  (⟨k - 1 - ((u' ++ [a]).length - 1 - t) + 1,
                      by simp at hu ⊢; omega⟩ : Fin k) =
                    ⟨k - 1 - (u'.length - 1 - t), by omega⟩ := by
                apply Fin.ext
                simp at hu ⊢
                omega
              rw [hidx1] at hov
              rw [← hov, hr_t, List.getElem_append_left hlt]
            · obtain rfl : t = u'.length := by simp at ht; omega
              have hidx2 :
                  (⟨k - 1 - ((u' ++ [a]).length - 1 - u'.length), by omega⟩ : Fin k) =
                    lastIdx := by
                apply Fin.ext
                dsimp [lastIdx]
                simp
              rw [hidx2, hstep.1]
              simp
          rw [ih (by simp at hu; omega) i r hr_no, zero_mul]
        · rw [mul_zero]
    let u_w : B' := fun idx : Fin k ↦ w[idx.1]'(by omega)
    have houter : rep.matrixWord w =
        Matrix.vecMulVec (fun i : Fin m ↦ rep.matrixWord w i (e.symm u_w))
          (fun j : Fin m ↦ if j = e.symm u_w then (1 : ℝ) else 0) := by
      ext i j
      simp only [Matrix.vecMulVec]
      by_cases hjw : j = e.symm u_w
      · subst hjw
        simp
      · have hno : ¬ matchesSuffix w (e j) := by
          intro hm_w
          apply hjw
          symm
          apply e.symm_apply_eq.mpr
          funext idx
          have hidx := hm_w idx.1 (by omega)
          have hfin : (⟨k - 1 - (w.length - 1 - idx.1), by omega⟩ : Fin k) = idx := by
            apply Fin.ext
            dsimp
            omega
          rw [hfin] at hidx
          exact hidx.symm
        simp [hjw, hcol_supp w (le_of_eq hw) i j hno]
    rw [houter]
    exact Matrix.rank_vecMulVec_le _ _

end HigherBlockMarkovRep

end Papers.arxiv_2604_11212
