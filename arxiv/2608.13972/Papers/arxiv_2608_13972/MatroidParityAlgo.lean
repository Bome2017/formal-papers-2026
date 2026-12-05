module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.MatroidParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable `O(n⁵ m³)` Optimal 2-Cover Algorithm (§4.1)

Formalizes the executable `O(n²)` rational nested 2-cover decomposition (`main.tex:1036-1042`) and
the `O(n⁵ m³)` optimal 2-cover algorithm (`main.tex:1070-1080`) of Hiroshi Hirai,
*Horospherically convex optimization for fractional subspace packing and its applications*
(`arXiv:2608.13972`).

## Main definitions

* `Papers.arxiv_2608_13972.twoCoverStepProg`: one greedy peeling step of the rational
  decomposition (`main.tex:1038-1040`).
* `Papers.arxiv_2608_13972.twoCoverDecompProg`: executable `O(n²)` rational nested 2-cover
  decomposition (`main.tex:1036-1042`).
* `Papers.arxiv_2608_13972.optTwoCoverProg`: executable `O(n⁵ m³)` algorithm computing an exact
  optimal 2-cover `(X, Y)` and exact `τ*` (`main.tex:1070-1080`).

## Main results

* `Papers.arxiv_2608_13972.evalRAM_twoCoverDecompProg_spec`: correctness of `twoCoverDecompProg`.
* `Papers.arxiv_2608_13972.fieldOps_twoCoverDecompProg`,
  `Papers.arxiv_2608_13972.ratOps_twoCoverDecompProg_le`: `0` field ops and `≤ 3n² + 7n + 2`
  rational ops.
* `Papers.arxiv_2608_13972.theorem_optTwoCover_algo`: exact optimality and `O(n⁵ m³)` complexity
  of `optTwoCoverProg` (`main.tex:1070-1080`).
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Finset Matrix EuclideanBuilding

section OptimalTwoCoverAlgorithm

variable {K : Type} [Field K] [DecidableEq K]

private def twoCoverStepBody {n : ℕ}
    (st : (Fin n → ℚ) × List (Fin (n + 1) × Fin (n + 1) × ℚ) × ℚ) (αNat βNat : ℕ) :
    AlgRAM K ((Fin n → ℚ) × List (Fin (n + 1) × Fin (n + 1) × ℚ) × ℚ) :=
  let q := st.1
  if hα : 0 < αNat ∧ αNat ≤ n then
    if hβ : βNat < n then do
      let negQ ← doSubQ 0 (q ⟨βNat, hβ⟩)
      let δ ← doMinQ (q ⟨αNat - 1, by omega⟩) negQ
      let ρ ← doMulQ 2 δ
      let sum' ← doAddQ st.2.2 ρ
      let q' ← mapFinProg fun j =>
        if j.val < αNat then doSubQ (q j) δ
        else if βNat ≤ j.val then doAddQ (q j) δ
        else pure (q j)
      pure (q', st.2.1 ++ [(⟨αNat, by omega⟩, ⟨βNat, by omega⟩, ρ)], sum')
    else do
      let δ := q ⟨αNat - 1, by omega⟩
      let ρ ← doMulQ 2 δ
      let sum' ← doAddQ st.2.2 ρ
      let q' ← mapFinProg fun j =>
        if j.val < αNat then doSubQ (q j) δ
        else if βNat ≤ j.val then doAddQ (q j) δ
        else pure (q j)
      pure (q', st.2.1 ++ [(⟨αNat, by omega⟩, ⟨min βNat n, by omega⟩, ρ)], sum')
  else if hβ : βNat < n then do
    let δ ← doSubQ 0 (q ⟨βNat, hβ⟩)
    let ρ ← doMulQ 2 δ
    let sum' ← doAddQ st.2.2 ρ
    let q' ← mapFinProg fun j =>
      if j.val < αNat then doSubQ (q j) δ
      else if βNat ≤ j.val then doAddQ (q j) δ
      else pure (q j)
    pure (q', st.2.1 ++ [(⟨min αNat n, by omega⟩, ⟨βNat, by omega⟩, ρ)], sum')
  else
    pure st

/-- One greedy step of the rational nested 2-cover decomposition (`main.tex:1036-1042`). -/
def twoCoverStepProg {n : ℕ}
    (st : (Fin n → ℚ) × List (Fin (n + 1) × Fin (n + 1) × ℚ) × ℚ) :
    AlgRAM K ((Fin n → ℚ) × List (Fin (n + 1) × Fin (n + 1) × ℚ) × ℚ) := do
  let q := st.1
  let αNat ← foldlRAM (fun c j => do
    let le0 ← doLeQ (q j) 0
    pure (if le0 then c else c + 1)) 0 (List.finRange n)
  let βNat ← foldlRAM (fun c j => do
    let ge0 ← doLeQ 0 (q j)
    pure (if ge0 then c + 1 else c)) 0 (List.finRange n)
  twoCoverStepBody st αNat βNat

/-- Executable `O(n²)` rational nested 2-cover decomposition (`main.tex:1036-1042`). -/
def twoCoverDecompProg {n : ℕ} (p : Fin n → ℚ) :
    AlgRAM K (List (Fin (n + 1) × Fin (n + 1) × ℚ)) := do
  let q0 ← mapFinProg fun j => doSubQ (p j) (1 / 2)
  let stEnd ← foldlRAM (fun st _ => twoCoverStepProg st) (q0, [], 0) (List.range n)
  let done ← doLeQ 1 stEnd.2.2
  if done then
    pure stEnd.2.1
  else
    let rem ← doSubQ 1 stEnd.2.2
    pure (stEnd.2.1 ++ [(0, Fin.last n, rem)])

private theorem foldl_count_finRange {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (List.finRange n).foldl (fun c j => if P j then c + 1 else c) 0 =
      (Finset.univ.filter P).card := by
  have hgen : ∀ (xs : List (Fin n)) (init : ℕ),
      xs.foldl (fun c j => if P j then c + 1 else c) init =
        init + (xs.filter (fun j => decide (P j))).length := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.filter_cons]
      by_cases hx : P x
      · simp only [hx, ↓reduceIte, decide_true, List.length_cons, ih]; omega
      · simp only [hx, ↓reduceIte, decide_false, Bool.false_eq_true, ih]
  rw [hgen, zero_add]
  have hnd : ((List.finRange n).filter (fun j => decide (P j))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext j; simp

private def maxRangeQ {n : ℕ} (q : Fin n → ℚ) : ℚ :=
  if h : 0 < n then max (max 0 (q ⟨0, h⟩)) (max 0 (-q ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩))
  else 0

private theorem fieldOps_updateQ {n : ℕ} (q : Fin n → ℚ) (αNat βNat : ℕ) (δ : ℚ) :
    fieldOps (mapFinProg (K := K) fun j : Fin n =>
      if j.val < αNat then doSubQ (q j) δ
      else if βNat ≤ j.val then doAddQ (q j) δ
      else pure (q j)) = 0 := by
  rw [fieldOps_mapFinProg]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h1 : j.val < αNat
  · simp [h1]
  · by_cases h2 : βNat ≤ j.val <;> simp [h1, h2]

private theorem ratOps_updateQ_le {n : ℕ} (q : Fin n → ℚ) (αNat βNat : ℕ) (δ : ℚ) :
    ratOps (mapFinProg (K := K) fun j : Fin n =>
      if j.val < αNat then doSubQ (q j) δ
      else if βNat ≤ j.val then doAddQ (q j) δ
      else pure (q j)) ≤ n := by
  rw [ratOps_mapFinProg]
  calc ∑ j : Fin n, ratOps (K := K) (if j.val < αNat then doSubQ (q j) δ
          else if βNat ≤ j.val then doAddQ (q j) δ else pure (q j))
      ≤ ∑ _j : Fin n, 1 := Finset.sum_le_sum fun j _ => by
        by_cases h1 : j.val < αNat
        · simp [h1]
        · by_cases h2 : βNat ≤ j.val <;> simp [h1, h2]
    _ = n := by simp

private theorem fieldOps_twoCoverStepBody {n : ℕ}
    (st : (Fin n → ℚ) × List (Fin (n + 1) × Fin (n + 1) × ℚ) × ℚ) (αNat βNat : ℕ) :
    fieldOps (twoCoverStepBody (K := K) st αNat βNat) = 0 := by
  unfold twoCoverStepBody
  split_ifs
  · simp only [fieldOps_bind, fieldOps_doSubQ, fieldOps_doMinQ, fieldOps_doMulQ, fieldOps_doAddQ,
      fieldOps_pure, fieldOps_updateQ, zero_add]
  · simp only [fieldOps_bind, fieldOps_doMulQ, fieldOps_doAddQ, fieldOps_pure, fieldOps_updateQ,
      zero_add]
  · simp only [fieldOps_bind, fieldOps_doSubQ, fieldOps_doMulQ, fieldOps_doAddQ, fieldOps_pure,
      fieldOps_updateQ, zero_add]
  · simp

private theorem ratOps_twoCoverStepBody_le {n : ℕ}
    (st : (Fin n → ℚ) × List (Fin (n + 1) × Fin (n + 1) × ℚ) × ℚ) (αNat βNat : ℕ) :
    ratOps (twoCoverStepBody (K := K) st αNat βNat) ≤ n + 6 := by
  unfold twoCoverStepBody
  split_ifs with hα hβ hβ'
  · simp only [ratOps_bind, ratOps_doSubQ, ratOps_doMinQ, ratOps_doMulQ, ratOps_doAddQ, ratOps_pure]
    have hm := ratOps_updateQ_le (K := K) st.1 αNat βNat
      (evalRAM (doMinQ (K := K) (st.1 ⟨αNat - 1, by omega⟩)
        (evalRAM (doSubQ (K := K) 0 (st.1 ⟨βNat, hβ⟩)))))
    omega
  · simp only [ratOps_bind, ratOps_doMulQ, ratOps_doAddQ, ratOps_pure]
    have hm := ratOps_updateQ_le (K := K) st.1 αNat βNat (st.1 ⟨αNat - 1, by omega⟩)
    omega
  · simp only [ratOps_bind, ratOps_doSubQ, ratOps_doMulQ, ratOps_doAddQ, ratOps_pure]
    have hm := ratOps_updateQ_le (K := K) st.1 αNat βNat
      (evalRAM (doSubQ (K := K) 0 (st.1 ⟨βNat, hβ'⟩)))
    omega
  · simp only [ratOps_pure]; omega

private theorem fieldOps_twoCoverStepProg {n : ℕ}
    (st : (Fin n → ℚ) × List (Fin (n + 1) × Fin (n + 1) × ℚ) × ℚ) :
    fieldOps (twoCoverStepProg (K := K) st) = 0 := by
  unfold twoCoverStepProg
  simp only [fieldOps_bind]
  have h1 : fieldOps (foldlRAM (K := K) (fun c j => do
      let le0 ← doLeQ (st.1 j) 0; pure (if le0 then c else c + 1)) 0 (List.finRange n)) = 0 :=
    Nat.eq_zero_of_le_zero <| by
      simpa using fieldOps_foldlRAM_le (K := K) (B := 0)
        (fun c j => do let le0 ← doLeQ (st.1 j) 0; pure (if le0 then c else c + 1))
        (fun _ _ => by simp) 0 (List.finRange n)
  have h2 : fieldOps (foldlRAM (K := K) (fun c j => do
      let ge0 ← doLeQ 0 (st.1 j); pure (if ge0 then c + 1 else c)) 0 (List.finRange n)) = 0 :=
    Nat.eq_zero_of_le_zero <| by
      simpa using fieldOps_foldlRAM_le (K := K) (B := 0)
        (fun c j => do let ge0 ← doLeQ 0 (st.1 j); pure (if ge0 then c + 1 else c))
        (fun _ _ => by simp) 0 (List.finRange n)
  rw [h1, h2, fieldOps_twoCoverStepBody]

private theorem ratOps_twoCoverStepProg_le {n : ℕ}
    (st : (Fin n → ℚ) × List (Fin (n + 1) × Fin (n + 1) × ℚ) × ℚ) :
    ratOps (twoCoverStepProg (K := K) st) ≤ 3 * n + 6 := by
  unfold twoCoverStepProg
  simp only [ratOps_bind]
  have h1 : ratOps (foldlRAM (K := K) (fun c j => do
      let le0 ← doLeQ (st.1 j) 0; pure (if le0 then c else c + 1)) 0 (List.finRange n)) ≤ n := by
    simpa using ratOps_foldlRAM_le (K := K) (B := 1)
      (fun c j => do let le0 ← doLeQ (st.1 j) 0; pure (if le0 then c else c + 1))
      (fun _ _ => by simp) 0 (List.finRange n)
  have h2 : ratOps (foldlRAM (K := K) (fun c j => do
      let ge0 ← doLeQ 0 (st.1 j); pure (if ge0 then c + 1 else c)) 0 (List.finRange n)) ≤ n := by
    simpa using ratOps_foldlRAM_le (K := K) (B := 1)
      (fun c j => do let ge0 ← doLeQ 0 (st.1 j); pure (if ge0 then c + 1 else c))
      (fun _ _ => by simp) 0 (List.finRange n)
  have h3 := ratOps_twoCoverStepBody_le (K := K) st
    (evalRAM (foldlRAM (K := K) (fun c j => do
      let le0 ← doLeQ (st.1 j) 0; pure (if le0 then c else c + 1)) 0 (List.finRange n)))
    (evalRAM (foldlRAM (K := K) (fun c j => do
      let ge0 ← doLeQ 0 (st.1 j); pure (if ge0 then c + 1 else c)) 0 (List.finRange n)))
  omega

theorem fieldOps_twoCoverDecompProg {n : ℕ} (p : Fin n → ℚ) :
    fieldOps (twoCoverDecompProg (K := K) p) = 0 := by
  unfold twoCoverDecompProg
  simp only [fieldOps_bind, fieldOps_mapFinProg, fieldOps_doSubQ, Finset.sum_const_zero, zero_add,
    fieldOps_doLeQ]
  set q0 := evalRAM (mapFinProg (K := K) fun j => doSubQ (p j) (1 / 2))
  have hf : fieldOps (foldlRAM (K := K) (fun st _ => twoCoverStepProg st)
      (q0, [], (0 : ℚ)) (List.range n)) = 0 :=
    Nat.eq_zero_of_le_zero <| by
      simpa using fieldOps_foldlRAM_le (K := K) (B := 0) (fun st _ => twoCoverStepProg st)
        (fun st _ => by rw [fieldOps_twoCoverStepProg]) (q0, [], (0 : ℚ)) (List.range n)
  rw [hf, zero_add]
  split_ifs <;> simp

theorem ratOps_twoCoverDecompProg_le {n : ℕ} (p : Fin n → ℚ) :
    ratOps (twoCoverDecompProg (K := K) p) ≤ 3 * n ^ 2 + 7 * n + 2 := by
  unfold twoCoverDecompProg
  simp only [ratOps_bind, ratOps_mapFinProg, ratOps_doSubQ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, ratOps_doLeQ]
  set q0 := evalRAM (mapFinProg (K := K) fun j => doSubQ (p j) (1 / 2))
  have hf := ratOps_foldlRAM_le (K := K) (B := 3 * n + 6) (fun st _ => twoCoverStepProg st)
    (fun st _ => ratOps_twoCoverStepProg_le st) (q0, [], (0 : ℚ)) (List.range n)
  simp only [List.length_range] at hf
  set stEnd := evalRAM (foldlRAM (K := K) (fun st _ => twoCoverStepProg st)
    (q0, [], (0 : ℚ)) (List.range n))
  have htail : ratOps (if evalRAM (doLeQ (K := K) 1 stEnd.2.2) = true then pure stEnd.2.1
      else do let rem ← doSubQ (K := K) 1 stEnd.2.2; pure (stEnd.2.1 ++ [(0, Fin.last n, rem)])) ≤
      1 := by
    split_ifs <;> simp
  have hmul : n * (3 * n + 6) = 3 * n ^ 2 + 6 * n := by ring
  omega

/-- Specification of `twoCoverDecompProg`: given an antitone `p : Fin n → ℚ` in `[0, 1]`,
`evalRAM (twoCoverDecompProg p)` is a nonempty strictly positive nested convex decomposition of `p`
into half-pair indicators `halfPairInd`. -/
theorem evalRAM_twoCoverDecompProg_spec {n : ℕ} {p : Fin n → ℚ}
    (hp_anti : Antitone p) (hp_box : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    let L := evalRAM (twoCoverDecompProg (K := K) p)
    let LR : List (Fin (n + 1) × Fin (n + 1) × ℝ) := L.map fun t => (t.1, t.2.1, (t.2.2 : ℝ))
    L ≠ [] ∧
    (∀ t ∈ LR, t.1 ≤ t.2.1 ∧ 0 < t.2.2) ∧
    LR.Pairwise (fun a b => b.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1) ∧
    (LR.map (fun t => t.2.2)).sum = 1 ∧
    (∀ j : Fin n, (p j : ℝ) = (LR.map (fun t => t.2.2 * halfPairInd t.1 t.2.1 j)).sum) := by
  dsimp only
  let q0 : Fin n → ℚ := fun j => p j - 1 / 2
  have hq0_anti : Antitone q0 := fun i j hij => sub_le_sub_right (hp_anti hij) _
  have hM0_le : maxRangeQ q0 ≤ 1 / 2 := by
    dsimp only [maxRangeQ]
    split_ifs with h
    · refine max_le (max_le (by norm_num) ?_) (max_le (by norm_num) ?_)
      · dsimp only [q0]; linarith [(hp_box ⟨0, h⟩).2]
      · dsimp only [q0]; linarith [(hp_box ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩).1]
    · norm_num
  let inv (r : ℕ) (st : (Fin n → ℚ) × List (Fin (n + 1) × Fin (n + 1) × ℚ) × ℚ) : Prop :=
    Antitone st.1 ∧
    (Finset.univ.filter fun j : Fin n => st.1 j ≠ 0).card ≤ n - r ∧
    st.2.2 = (st.2.1.map (fun t => t.2.2)).sum ∧
    st.2.2 + 2 * maxRangeQ st.1 = 2 * maxRangeQ q0 ∧
    (∀ t ∈ st.2.1, t.1 ≤ t.2.1 ∧ 0 < t.2.2 ∧
      (Finset.univ.filter fun i : Fin n => 0 < st.1 i).card ≤ t.1.val ∧
      t.2.1.val ≤ (Finset.univ.filter fun i : Fin n => 0 ≤ st.1 i).card) ∧
    st.2.1.Pairwise (fun a b => b.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1) ∧
    (∀ j : Fin n, (q0 j : ℝ) = (st.1 j : ℝ) +
      (st.2.1.map (fun t => (t.2.2 : ℝ) * (halfPairInd t.1 t.2.1 j - 1 / 2))).sum)
  have hstep : ∀ {r : ℕ} {st : (Fin n → ℚ) × List (Fin (n + 1) × Fin (n + 1) × ℚ) × ℚ},
      r < n → inv r st → inv (r + 1) (evalRAM (twoCoverStepProg (K := K) st)) := by
    intro r st hr ⟨hq_anti, hcard, hsum, hM, hacc_val, hacc_pw, hrep⟩
    unfold twoCoverStepProg
    simp only [evalRAM_bind, evalRAM_foldlRAM, evalRAM_doLeQ, evalRAM_pure]
    have hα_eq : (List.finRange n).foldl
        (fun c j => if decide (st.1 j ≤ 0) then c else c + 1) 0 =
        (Finset.univ.filter fun i : Fin n => 0 < st.1 i).card := by
      have h1 : (fun c (j : Fin n) => if decide (st.1 j ≤ 0) then c else c + 1) =
          (fun c (j : Fin n) => if 0 < st.1 j then c + 1 else c) := by
        funext c j
        by_cases h : 0 < st.1 j
        · have hnot : ¬ st.1 j ≤ 0 := not_le.mpr h; simp [h, hnot]
        · have hle : st.1 j ≤ 0 := le_of_not_gt h; simp [h, hle]
      rw [h1]
      exact foldl_count_finRange (fun j : Fin n => 0 < st.1 j)
    have hβ_eq : (List.finRange n).foldl
        (fun c j => if decide (0 ≤ st.1 j) then c + 1 else c) 0 =
        (Finset.univ.filter fun i : Fin n => 0 ≤ st.1 i).card := by
      have h1 : (fun c (j : Fin n) => if decide (0 ≤ st.1 j) then c + 1 else c) =
          (fun c (j : Fin n) => if 0 ≤ st.1 j then c + 1 else c) := by
        funext c j; by_cases h : 0 ≤ st.1 j <;> simp [h]
      rw [h1]
      exact foldl_count_finRange (fun j : Fin n => 0 ≤ st.1 j)
    rw [hα_eq, hβ_eq]
    unfold twoCoverStepBody
    set α := (Finset.univ.filter fun i : Fin n => 0 < st.1 i).card
    set β := (Finset.univ.filter fun i : Fin n => 0 ≤ st.1 i).card
    have hα_le_β : α ≤ β :=
      Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact le_of_lt hi
    have hβ_le_n : β ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_filter_le Finset.univ (fun i : Fin n => 0 ≤ st.1 i)
    have hα_le_n : α ≤ n := hα_le_β.trans hβ_le_n
    have hpos_iff : ∀ j : Fin n, 0 < st.1 j ↔ j.val < α :=
      fun j => antitone_pos_iff_lt_card hq_anti j
    have hnn_iff : ∀ j : Fin n, 0 ≤ st.1 j ↔ j.val < β :=
      fun j => antitone_nonneg_iff_lt_card hq_anti j
    have hactive : ∀ (δ : ℚ), 0 < δ → (0 < α ∨ β < n) →
        (∀ j : Fin n, j.val < α → δ ≤ st.1 j) →
        (∀ j : Fin n, β ≤ j.val → δ ≤ -st.1 j) →
        ((∃ j : Fin n, j.val < α ∧ st.1 j = δ) ∨ (∃ j : Fin n, β ≤ j.val ∧ st.1 j = -δ)) →
        let q' : Fin n → ℚ := fun j =>
          if j.val < α then st.1 j - δ else if β ≤ j.val then st.1 j + δ else st.1 j
        let head : Fin (n + 1) × Fin (n + 1) × ℚ :=
          (⟨α, by omega⟩, ⟨β, by omega⟩, 2 * δ)
        inv (r + 1) (q', st.2.1 ++ [head], st.2.2 + 2 * δ) := by
      intro δ hδ_pos hne_or hδ_pos_le hδ_neg_le hhit q' head
      have hn_pos : 0 < n := by omega
      have hq'_anti : Antitone q' := by
        intro j₁ j₂ hle
        have hj12 : j₁.val ≤ j₂.val := hle
        dsimp only [q']
        by_cases h1a : j₁.val < α
        · simp only [h1a, ↓reduceIte]
          by_cases h2a : j₂.val < α
          · simp only [h2a, ↓reduceIte]; exact sub_le_sub_right (hq_anti hle) δ
          · simp only [h2a, ↓reduceIte]
            by_cases h2b : β ≤ j₂.val
            · simp only [h2b, ↓reduceIte]; linarith [hδ_pos_le j₁ h1a, hδ_neg_le j₂ h2b]
            · simp only [h2b, ↓reduceIte]
              have hq2_le : st.1 j₂ ≤ 0 := le_of_not_gt fun h => h2a ((hpos_iff j₂).mp h)
              linarith [hδ_pos_le j₁ h1a]
        · have h2a : ¬ j₂.val < α := by omega
          simp only [h1a, h2a, ↓reduceIte]
          by_cases h1b : β ≤ j₁.val
          · have h2b : β ≤ j₂.val := by omega
            simp only [h1b, h2b, ↓reduceIte]; linarith [hq_anti hle]
          · simp only [h1b, ↓reduceIte]
            by_cases h2b : β ≤ j₂.val
            · simp only [h2b, ↓reduceIte]
              have hq1_ge : 0 ≤ st.1 j₁ := (hnn_iff j₁).mpr (by omega)
              linarith [hδ_neg_le j₂ h2b]
            · simp only [h2b, ↓reduceIte]; exact hq_anti hle
      have hα'_le : (Finset.univ.filter fun i : Fin n => 0 < q' i).card ≤ α := by
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        dsimp only [q'] at hi
        by_cases hia : i.val < α
        · exact (hpos_iff i).mpr hia
        · simp only [hia, ↓reduceIte] at hi
          by_cases hib : β ≤ i.val
          · simp only [hib, ↓reduceIte] at hi; linarith [hδ_neg_le i hib]
          · simp only [hib, ↓reduceIte] at hi; exact hi
      have hβ_le' : β ≤ (Finset.univ.filter fun i : Fin n => 0 ≤ q' i).card := by
        refine Finset.card_le_card fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hlt_β : i.val < β := (hnn_iff i).mp hi
        dsimp only [q']
        by_cases hia : i.val < α
        · simp only [hia, ↓reduceIte]; exact sub_nonneg.mpr (hδ_pos_le i hia)
        · have hnb : ¬ β ≤ i.val := by omega
          simp only [hia, hnb, ↓reduceIte]; exact hi
      have hsupp_lt : (Finset.univ.filter fun j : Fin n => q' j ≠ 0).card <
          (Finset.univ.filter fun j : Fin n => st.1 j ≠ 0).card := by
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          intro hq0; apply hj; dsimp only [q']
          by_cases hja : j.val < α
          · exfalso; linarith [(hpos_iff j).mpr hja]
          · by_cases hjb : β ≤ j.val
            · exfalso; have := (hnn_iff j).mp (le_of_eq hq0.symm); omega
            · simp [hja, hjb, hq0]
        · intro hsub
          rcases hhit with ⟨j, hja, hjeq⟩ | ⟨j, hjb, hjeq⟩
          · have hmem : j ∈ Finset.univ.filter fun i : Fin n => st.1 i ≠ 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
            have hmem' := hsub hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, q', hja, ↓reduceIte,
              hjeq, sub_self, ne_eq, not_true_eq_false] at hmem'
          · have hmem : j ∈ Finset.univ.filter fun i : Fin n => st.1 i ≠ 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
            have hmem' := hsub hmem
            have hna : ¬ j.val < α := by omega
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, q', hna, hjb, ↓reduceIte,
              hjeq, neg_add_cancel, ne_eq, not_true_eq_false] at hmem'
      have hM_drop : maxRangeQ q' + δ = maxRangeQ st.1 := by
        dsimp only [maxRangeQ]
        simp only [hn_pos, ↓reduceDIte]
        set i0 : Fin n := ⟨0, hn_pos⟩
        set il : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩
        by_cases hα : 0 < α
        · have h0_lt : i0.val < α := by dsimp [i0]; omega
          have hq0_pos : 0 < st.1 i0 := (hpos_iff i0).mpr h0_lt
          have hq'0 : q' i0 = st.1 i0 - δ := by simp [q', h0_lt]
          have hq'0_nn : 0 ≤ q' i0 := by rw [hq'0]; linarith [hδ_pos_le i0 h0_lt]
          by_cases hβ : β < n
          · have hl_ge : β ≤ il.val := by dsimp [il]; omega
            have hna : ¬ il.val < α := by dsimp [il]; omega
            have hql_neg : st.1 il < 0 := lt_of_not_ge fun h => by
              have := (hnn_iff il).mp h; dsimp [il] at this; omega
            have hq'l : q' il = st.1 il + δ := by simp [q', hna, hl_ge]
            have hq'l_np : 0 ≤ -q' il := by rw [hq'l]; linarith [hδ_neg_le il hl_ge]
            rw [max_eq_right hq'0_nn, max_eq_right hq'l_np, max_eq_right (le_of_lt hq0_pos),
              max_eq_right (le_of_lt (neg_pos.mpr hql_neg)), hq'0, hq'l]
            rcases le_total (st.1 i0) (-st.1 il) with hle | hle
            · rw [max_eq_right (by linarith), max_eq_right hle]; ring
            · rw [max_eq_left (by linarith), max_eq_left hle]; ring
          · have hl_lt : il.val < β := by dsimp [il]; omega
            have hql_nn : 0 ≤ st.1 il := (hnn_iff il).mpr hl_lt
            have hq'l_nn : 0 ≤ q' il := by
              dsimp only [q']
              by_cases h1 : il.val < α
              · simp only [h1, ↓reduceIte]; linarith [hδ_pos_le il h1]
              · have h2 : ¬ β ≤ il.val := by omega
                simp only [h1, h2, ↓reduceIte]; exact hql_nn
            rw [max_eq_right hq'0_nn, max_eq_left (by linarith : -q' il ≤ 0),
              max_eq_right (le_of_lt hq0_pos), max_eq_left (by linarith : -st.1 il ≤ 0),
              max_eq_left hq'0_nn, max_eq_left (le_of_lt hq0_pos), hq'0]
            ring
        · have hβ : β < n := by omega
          have h0_na : ¬ i0.val < α := by dsimp [i0]; omega
          have hq0_np : st.1 i0 ≤ 0 := le_of_not_gt fun h => h0_na ((hpos_iff i0).mp h)
          have hq'0_np : q' i0 ≤ 0 := by
            dsimp only [q']
            simp only [h0_na, ↓reduceIte]
            by_cases h2 : β ≤ i0.val
            · simp only [h2, ↓reduceIte]; linarith [hδ_neg_le i0 h2]
            · simp only [h2, ↓reduceIte]; exact hq0_np
          have hl_ge : β ≤ il.val := by dsimp [il]; omega
          have hl_na : ¬ il.val < α := by dsimp [il]; omega
          have hql_neg : st.1 il < 0 := lt_of_not_ge fun h => by
            have := (hnn_iff il).mp h; dsimp [il] at this; omega
          have hq'l : q' il = st.1 il + δ := by simp [q', hl_na, hl_ge]
          have hq'l_np : 0 ≤ -q' il := by rw [hq'l]; linarith [hδ_neg_le il hl_ge]
          rw [max_eq_left hq'0_np, max_eq_right hq'l_np, max_eq_left hq0_np,
            max_eq_right (le_of_lt (neg_pos.mpr hql_neg)),
            max_eq_right hq'l_np, max_eq_right (le_of_lt (neg_pos.mpr hql_neg)), hq'l]
          ring
      refine ⟨hq'_anti, by dsimp only; omega, ?_, by linarith, ?_, ?_, ?_⟩
      · simp [hsum, head]
      · intro t ht
        rcases List.mem_append.mp ht with ht1 | hts
        · obtain ⟨h1, h2, h3, h4⟩ := hacc_val t ht1
          exact ⟨h1, h2, hα'_le.trans h3, h4.trans hβ_le'⟩
        · rw [List.mem_singleton] at hts; subst hts
          exact ⟨hα_le_β, by linarith, hα'_le, hβ_le'⟩
      · rw [List.pairwise_append]
        refine ⟨hacc_pw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨_, _, h3, h4⟩ := hacc_val a ha
        exact ⟨h3, h4⟩
      · intro j
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, head]
        rw [halfPairInd_sub_half (show (⟨α, by omega⟩ : Fin (n + 1)) ≤ ⟨β, by omega⟩ from hα_le_β)]
        rw [hrep j]
        dsimp only [q']
        by_cases hja : j.val < α
        · have hnb : ¬ β ≤ j.val := by omega
          simp [hja, hnb]; ring
        · by_cases hjb : β ≤ j.val
          · simp [hja, hjb]; ring
          · simp [hja, hjb]
    by_cases hα : 0 < α ∧ α ≤ n
    · by_cases hβ : β < n
      · rw [dite_eq_left hα, dite_eq_left hβ]
        simp only [evalRAM_bind, evalRAM_doSubQ, evalRAM_doMinQ, evalRAM_doMulQ, evalRAM_doAddQ,
          evalRAM_mapFinProg, evalRAM_pure, zero_sub]
        set δ := min (st.1 ⟨α - 1, by omega⟩) (-st.1 ⟨β, hβ⟩)
        have hδ_pos : 0 < δ := lt_min ((hpos_iff ⟨α - 1, by omega⟩).mpr (by dsimp; omega))
          (neg_pos.mpr (lt_of_not_ge fun h => by
            have := (hnn_iff ⟨β, hβ⟩).mp h; dsimp at this; omega))
        have hhit : (∃ j : Fin n, j.val < α ∧ st.1 j = δ) ∨
            (∃ j : Fin n, β ≤ j.val ∧ st.1 j = -δ) := by
          rcases le_total (st.1 ⟨α - 1, by omega⟩) (-st.1 ⟨β, hβ⟩) with hle | hle
          · exact Or.inl ⟨⟨α - 1, by omega⟩, by dsimp; omega, by simp [δ, min_eq_left hle]⟩
          · exact Or.inr ⟨⟨β, hβ⟩, le_rfl, by simp [δ, min_eq_right hle]⟩
        have hres := hactive δ hδ_pos (Or.inl hα.1)
          (fun j hj => le_trans (min_le_left _ _) (hq_anti (Fin.le_def.mpr (by dsimp; omega))))
          (fun j hj => le_trans (min_le_right _ _)
            (neg_le_neg (hq_anti (Fin.le_def.mpr (by dsimp; omega))))) hhit
        simpa only [apply_ite evalRAM, evalRAM_doSubQ, evalRAM_doAddQ, evalRAM_pure] using hres
      · rw [dite_eq_left hα, dite_eq_right hβ]
        simp only [evalRAM_bind, evalRAM_doMulQ, evalRAM_doAddQ, evalRAM_mapFinProg, evalRAM_pure]
        set δ := st.1 ⟨α - 1, by omega⟩
        have hδ_pos : 0 < δ := (hpos_iff ⟨α - 1, by omega⟩).mpr (by dsimp; omega)
        have hres := hactive δ hδ_pos (Or.inl hα.1)
          (fun j hj => hq_anti (Fin.le_def.mpr (by dsimp; omega)))
          (fun j hj => by omega)
          (Or.inl ⟨⟨α - 1, by omega⟩, by dsimp; omega, rfl⟩)
        have hEq : (⟨min β n, by omega⟩ : Fin (n + 1)) = ⟨β, by omega⟩ :=
          Fin.ext (Nat.min_eq_left hβ_le_n)
        simpa only [hEq, apply_ite evalRAM, evalRAM_doSubQ, evalRAM_doAddQ, evalRAM_pure] using hres
    · by_cases hβ : β < n
      · rw [dite_eq_right hα, dite_eq_left hβ]
        simp only [evalRAM_bind, evalRAM_doSubQ, evalRAM_doMulQ, evalRAM_doAddQ,
          evalRAM_mapFinProg, evalRAM_pure, zero_sub]
        set δ := -st.1 ⟨β, hβ⟩
        have hδ_pos : 0 < δ := neg_pos.mpr (lt_of_not_ge fun h => by
          have := (hnn_iff ⟨β, hβ⟩).mp h; dsimp at this; omega)
        have hres := hactive δ hδ_pos (Or.inr hβ)
          (fun j hj => by omega)
          (fun j hj => neg_le_neg (hq_anti (Fin.le_def.mpr (by dsimp; omega))))
          (Or.inr ⟨⟨β, hβ⟩, le_rfl, by simp [δ]⟩)
        have hEq : (⟨min α n, by omega⟩ : Fin (n + 1)) = ⟨α, by omega⟩ :=
          Fin.ext (Nat.min_eq_left hα_le_n)
        simpa only [hEq, apply_ite evalRAM, evalRAM_doSubQ, evalRAM_doAddQ, evalRAM_pure] using hres
      · rw [dite_eq_right hα, dite_eq_right hβ]
        simp only [evalRAM_pure]
        have hq0 : ∀ j : Fin n, st.1 j = 0 := fun j => by
          have hnp : st.1 j ≤ 0 := le_of_not_gt fun h => by
            have := (hpos_iff j).mp h; omega
          have hnn : 0 ≤ st.1 j := (hnn_iff j).mpr (by omega)
          linarith
        have hcard0 : (Finset.univ.filter fun j : Fin n => st.1 j ≠ 0).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ => not_not.mpr (hq0 j))
        exact ⟨hq_anti, by omega, hsum, hM, hacc_val, hacc_pw, hrep⟩
  have hloop : ∀ r ≤ n, inv r ((List.range r).foldl
      (fun st _ => evalRAM (twoCoverStepProg (K := K) st)) (q0, [], 0)) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨hq0_anti, ?_, rfl, by ring, by simp, List.Pairwise.nil, fun j => by simp⟩
      simpa [Fintype.card_fin] using Finset.card_filter_le Finset.univ (fun j : Fin n => q0 j ≠ 0)
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep (Nat.lt_of_succ_le hr) (ih (Nat.le_of_succ_le hr))
  obtain ⟨_, hcard_end, hsum_end, hM_end, hacc_val, hacc_pw, hrep_end⟩ := hloop n le_rfl
  set stEnd := (List.range n).foldl
    (fun st _ => evalRAM (twoCoverStepProg (K := K) st)) (q0, [], 0)
  have hq_end : ∀ j : Fin n, stEnd.1 j = 0 := fun j => by
    by_contra hne
    have hpos : 0 < (Finset.univ.filter fun i : Fin n => stEnd.1 i ≠ 0).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    omega
  have hM_end0 : maxRangeQ stEnd.1 = 0 := by
    dsimp only [maxRangeQ]; split_ifs <;> simp [hq_end]
  have hsum_le1 : stEnd.2.2 ≤ 1 := by linarith
  have hdeq : evalRAM (twoCoverDecompProg (K := K) p) =
      if 1 ≤ stEnd.2.2 then stEnd.2.1 else stEnd.2.1 ++ [(0, Fin.last n, 1 - stEnd.2.2)] := by
    unfold twoCoverDecompProg
    simp only [evalRAM_bind, evalRAM_mapFinProg, evalRAM_doSubQ, evalRAM_foldlRAM, evalRAM_doLeQ]
    change evalRAM (if decide (1 ≤ stEnd.2.2) = true then pure stEnd.2.1
      else do let rem ← doSubQ 1 stEnd.2.2; pure (stEnd.2.1 ++ [(0, Fin.last n, rem)])) = _
    by_cases h1 : 1 ≤ stEnd.2.2 <;> simp [h1]
  set L := evalRAM (twoCoverDecompProg (K := K) p)
  set LR : List (Fin (n + 1) × Fin (n + 1) × ℝ) := L.map fun t => (t.1, t.2.1, (t.2.2 : ℝ))
  have hLR_val : ∀ t ∈ LR, t.1 ≤ t.2.1 ∧ 0 < t.2.2 := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    rw [hdeq] at hu
    split_ifs at hu with h1
    · obtain ⟨h1', h2', _, _⟩ := hacc_val u hu
      exact ⟨h1', Rat.cast_pos.mpr h2'⟩
    · rcases List.mem_append.mp hu with hu1 | hus
      · obtain ⟨h1', h2', _, _⟩ := hacc_val u hu1
        exact ⟨h1', Rat.cast_pos.mpr h2'⟩
      · rw [List.mem_singleton] at hus; subst hus
        exact ⟨Fin.zero_le _, Rat.cast_pos.mpr (by linarith)⟩
  have hLR_pw : LR.Pairwise (fun a b => b.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1) := by
    have hL_pw : L.Pairwise (fun a b => b.1 ≤ a.1 ∧ a.2.1 ≤ b.2.1) := by
      rw [hdeq]
      split_ifs with h1
      · exact hacc_pw
      · rw [List.pairwise_append]
        refine ⟨hacc_pw, List.pairwise_singleton _ _, fun a _ b hb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        exact ⟨Fin.zero_le _, Fin.le_last _⟩
    exact List.pairwise_map.mpr hL_pw
  have hLR_sum : (LR.map (fun t => t.2.2)).sum = 1 := by
    have hq_sum : (L.map (fun t => t.2.2)).sum = 1 := by
      rw [hdeq]
      split_ifs with h1
      · linarith
      · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, ← hsum_end]
        ring
    have hcast_sum : ∀ xs : List (Fin (n + 1) × Fin (n + 1) × ℚ),
        ((xs.map fun t => (t.1, t.2.1, (t.2.2 : ℝ))).map (fun t => t.2.2)).sum =
          (((xs.map (fun t => t.2.2) : List ℚ).sum : ℚ) : ℝ) := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]
    rw [hcast_sum L, hq_sum, Rat.cast_one]
  have hL_ne : L ≠ [] := by
    intro hnil
    have : LR = [] := by simp [LR, hnil]
    rw [this] at hLR_sum; norm_num at hLR_sum
  have hLR_rep : ∀ j : Fin n,
      (p j : ℝ) = (LR.map (fun t => t.2.2 * halfPairInd t.1 t.2.1 j)).sum := by
    intro j
    have hshift : (LR.map (fun t => t.2.2 * (halfPairInd t.1 t.2.1 j - 1 / 2))).sum =
        (LR.map (fun t => t.2.2 * halfPairInd t.1 t.2.1 j)).sum -
          (LR.map (fun t => t.2.2)).sum * (1 / 2) := by
      clear hLR_val hLR_pw hLR_sum hL_ne
      induction LR with
      | nil => simp
      | cons t xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hq_eq : (q0 j : ℝ) =
        (LR.map (fun t => t.2.2 * (halfPairInd t.1 t.2.1 j - 1 / 2))).sum := by
      have hmap_comp : (LR.map (fun t => t.2.2 * (halfPairInd t.1 t.2.1 j - 1 / 2))).sum =
          (L.map (fun t => (t.2.2 : ℝ) * (halfPairInd t.1 t.2.1 j - 1 / 2))).sum := by
        simp [LR, List.map_map, Function.comp_def]
      rw [hmap_comp, hdeq]
      have hrep_j := hrep_end j
      rw [hq_end j, Rat.cast_zero, zero_add] at hrep_j
      split_ifs with h1
      · exact hrep_j
      · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, ← hrep_j]
        have hhalf : halfPairInd (0 : Fin (n + 1)) (Fin.last n) j = 1 / 2 := by
          rw [halfPairInd_eq_avg]
          have hlt : j.val < n := j.isLt
          have h0 : ¬ j.val < 0 := Nat.not_lt_zero _
          simp [Fin.val_last, h0, hlt]
        rw [hhalf]; ring
    rw [hshift, hLR_sum] at hq_eq
    dsimp only [q0] at hq_eq
    push_cast at hq_eq
    linarith
  exact ⟨hL_ne, hLR_val, hLR_pw, hLR_sum, hLR_rep⟩

/-- Pick a pair `(α, β)` from a list minimizing `α.val + β.val` (pure index scan, 0 RAM ops). -/
def minPairBySum {n : ℕ} :
    List (Fin (n + 1) × Fin (n + 1) × ℚ) → Fin (n + 1) × Fin (n + 1)
  | [] => (0, Fin.last n)
  | (α, β, _) :: rest =>
    rest.foldl (fun best t =>
      if t.1.val + t.2.1.val ≤ best.1.val + best.2.val then (t.1, t.2.1) else best) (α, β)

private theorem minPairBySum_spec {n : ℕ} {L : List (Fin (n + 1) × Fin (n + 1) × ℚ)}
    (hL : L ≠ []) :
    (∃ t ∈ L, t.1 = (minPairBySum L).1 ∧ t.2.1 = (minPairBySum L).2) ∧
    (∀ t ∈ L, (minPairBySum L).1.val + (minPairBySum L).2.val ≤ t.1.val + t.2.1.val) := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons hd tl =>
    have hfold : ∀ (xs : List (Fin (n + 1) × Fin (n + 1) × ℚ)) (init : Fin (n + 1) × Fin (n + 1)),
        let res := xs.foldl (fun best t =>
          if t.1.val + t.2.1.val ≤ best.1.val + best.2.val then (t.1, t.2.1) else best) init
        (res = init ∨ ∃ t ∈ xs, t.1 = res.1 ∧ t.2.1 = res.2) ∧
        res.1.val + res.2.val ≤ init.1.val + init.2.val ∧
        (∀ t ∈ xs, res.1.val + res.2.val ≤ t.1.val + t.2.1.val) := by
      intro xs
      induction xs with
      | nil => intro init; exact ⟨Or.inl rfl, le_rfl, fun _ h => by cases h⟩
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons]
        split_ifs with hle
        · obtain ⟨hmem, hle1, hall⟩ := ih (x.1, x.2.1)
          refine ⟨?_, hle1.trans hle, fun t ht => ?_⟩
          · rcases hmem with heq | ⟨t, ht, h1, h2⟩
            · exact Or.inr ⟨x, List.mem_cons_self .., congrArg Prod.fst heq.symm,
                congrArg Prod.snd heq.symm⟩
            · exact Or.inr ⟨t, List.mem_cons_of_mem x ht, h1, h2⟩
          · rcases List.mem_cons.mp ht with rfl | ht'
            · exact hle1
            · exact hall t ht'
        · obtain ⟨hmem, hle1, hall⟩ := ih init
          refine ⟨?_, hle1, fun t ht => ?_⟩
          · rcases hmem with heq | ⟨t, ht, h1, h2⟩
            · exact Or.inl heq
            · exact Or.inr ⟨t, List.mem_cons_of_mem x ht, h1, h2⟩
          · rcases List.mem_cons.mp ht with rfl | ht'
            · omega
            · exact hall t ht'
    obtain ⟨hmem, hle_hd, hall_tl⟩ := hfold tl (hd.1, hd.2.1)
    refine ⟨?_, fun t ht => ?_⟩
    · rcases hmem with heq | ⟨t, ht, h1, h2⟩
      · exact ⟨hd, List.mem_cons_self .., congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩
      · exact ⟨t, List.mem_cons_of_mem hd ht, h1, h2⟩
    · rcases List.mem_cons.mp ht with rfl | ht'
      · exact hle_hd
      · exact hall_tl t ht'

/-- **Executable `O(n⁵ m³)` optimal 2-cover algorithm** (`main.tex:1070-1080`):
runs `approxHittingSubspaceProg` with accuracy `ε = 1/3 < 1/2`, decomposes the antitone rational
vector `p` via `twoCoverDecompProg`, and returns `(V, α, β, (α + β)/2)` encoding an exact optimal
2-cover `(F(V)_α, F(V)_β)` and the exact optimal value `τ*`. -/
def optTwoCoverProg {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K) :
    AlgRAM K (Matrix (Fin n) (Fin n) K × Fin (n + 1) × Fin (n + 1) × ℚ) := do
  let vp ← approxHittingSubspaceProg S_mat (1 / 3)
  let L ← twoCoverDecompProg vp.2
  let best := minPairBySum L
  let sumQ ← doAddQ (best.1.val : ℚ) (best.2.val : ℚ)
  let val ← doDivQ sumQ 2
  pure (vp.1, best.1, best.2, val)

/-- **Correctness and `O(n⁵ m³)` complexity of `optTwoCoverProg`** (`main.tex:1070-1080`):
when every subspace `S_k` has `dim S_k = 2`, `optTwoCoverProg S_mat` computes an exact optimal
2-cover `(X, Y)` and the exact optimal value `τ*` in `O(n⁵ m³)` algebraic RAM operations. -/
theorem theorem_optTwoCover_algo {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hd2 : ∀ k, d k = 2)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h)) :
    let S : Fin m → Submodule K (Fin n → K) :=
      fun k => Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
    let res := evalRAM (optTwoCoverProg S_mat)
    ∃ hV : IsUnit res.1.det,
      let F := CompleteFlag.ofBasis (basisOfMatrix res.1 hV)
      let X := F.subspace res.2.1
      let Y := F.subspace res.2.2.1
      IsTwoCover S X Y ∧
      ((Module.finrank K X : ℝ) + (Module.finrank K Y : ℝ)) / 2 = tauStarUnweighted S ∧
      (res.2.2.2 : ℝ) = tauStarUnweighted S ∧
      (1 ≤ n → 1 ≤ m → totalOps (optTwoCoverProg S_mat) ≤ 270016 * n ^ 5 * m ^ 3) := by
  dsimp only
  set S : Fin m → Submodule K (Fin n → K) :=
    fun k => Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
  have hS_dim2 : ∀ k, Module.finrank K (S k) = 2 := fun k => by
    have hfr := finrank_span_eq_card (hS_li k)
    simpa [S, Fintype.card_fin, hd2 k] using hfr
  have hd_pos : ∀ k, 1 ≤ d k := fun k => by rw [hd2 k]; omega
  obtain ⟨hV, hp, hfeas_hit, _, hobj_le, hops_approx⟩ :=
    theorem_main_fptas S_mat hd_pos hS_li (by norm_num : (0 : ℚ) < 1 / 3)
  set vp := evalRAM (approxHittingSubspaceProg S_mat (1 / 3))
  have hp_box : ∀ j : Fin n, 0 ≤ vp.2 j ∧ vp.2 j ≤ 1 :=
    approxHittingSubspaceProg_box S_mat hd_pos hS_li (by norm_num : (0 : ℚ) < 1 / 3)
  obtain ⟨hL_ne, hLR_val, hLR_pw, hLR_sum, hLR_rep⟩ :=
    evalRAM_twoCoverDecompProg_spec (K := K) hp hp_box
  set L := evalRAM (twoCoverDecompProg (K := K) vp.2)
  set LR := L.map fun t => (t.1, t.2.1, (t.2.2 : ℝ))
  let F := CompleteFlag.ofBasis (basisOfMatrix vp.1 hV)
  have hdual_feas : IsDualFeasible S (fun _ => 1)
      (dualFinsuppOfRep ⟨fun j => (vp.2 j : ℝ), antitone_ratCast hp, F⟩) 0 := by
    let rep : BuildingRep K n := ⟨fun j => (vp.2 j : ℝ), antitone_ratCast hp, F⟩
    have hpt_eq : buildingPointOfMatrix vp.1 hV vp.2 hp = EuclideanBuilding.mk rep := by
      have hanti : Antitone (fun i : Fin n =>
          (WithLp.toLp 2 fun j : Fin n => (vp.2 j : ℝ) : EuclideanSpace ℝ (Fin n))
            (Equiv.refl _ i)) := antitone_ratCast hp
      rw [buildingPointOfMatrix_eq_apartmentMap,
        apartmentMap_eq_of_antitone (basisOfMatrix vp.1 hV) _ hanti, ofPair_eq]
      apply mk_eq_mk_of_rel
      exact ⟨rfl, fun i _ _ => by simp [rep, F]⟩
    refine ⟨dualFinsuppOfRep_nonneg (fun j => Rat.cast_nonneg.mpr (hp_box j).1),
      fun _ => le_rfl, fun k => ?_⟩
    have hk := hfeas_hit.2 k
    rw [dualFinsuppOfMatrix_subspace (S k) vp.1 hV vp.2 hp, busemannSubspace_eq, neg_neg,
      hpt_eq] at hk
    rw [dualFinsuppOfRep_subspace (S k) rep]
    simpa [add_zero] using hk
  have hLR_cov := nested_decomp_isTwoCover hS_dim2 F (antitone_ratCast hp) hdual_feas
    LR hLR_val hLR_pw hLR_sum hLR_rep
  obtain ⟨⟨tBest, htBest_mem, htBest_1, htBest_2⟩, hmin_all⟩ := minPairBySum_spec hL_ne
  set best := minPairBySum L
  have htBest_LR : (best.1, best.2, (tBest.2.2 : ℝ)) ∈ LR := by
    refine List.mem_map.mpr ⟨tBest, htBest_mem, ?_⟩
    rw [htBest_1, htBest_2]
  have hcov_best : IsTwoCover S (F.subspace best.1) (F.subspace best.2) := hLR_cov _ htBest_LR
  have hge : tauStarUnweighted S ≤
      ((Module.finrank K (F.subspace best.1) : ℝ) +
        (Module.finrank K (F.subspace best.2) : ℝ)) / 2 :=
    tauStarUnweighted_le_of_isTwoCover hcov_best
  have hsum_p : ∑ j : Fin n, (vp.2 j : ℝ) = hittingObj (dualFinsuppOfMatrix vp.1 hV vp.2 hp) := by
    rw [dualFinsuppOfMatrix_hittingObj, busemannNegTop_eq]
    refine Finset.sum_congr rfl fun j _ => (vec_buildingPointOfMatrix vp.1 hV vp.2 hp j).symm
  have hbest_le_sum : ((best.1.val : ℝ) + (best.2.val : ℝ)) / 2 ≤ ∑ j : Fin n, (vp.2 j : ℝ) := by
    have havg : ∑ j : Fin n, (vp.2 j : ℝ) =
        (LR.map (fun t => t.2.2 * (((t.1.val : ℝ) + (t.2.1.val : ℝ)) / 2))).sum := by
      simp_rw [hLR_rep]
      have hswap : ∀ xs : List (Fin (n + 1) × Fin (n + 1) × ℝ),
          ∑ j : Fin n, (xs.map (fun t => t.2.2 * halfPairInd t.1 t.2.1 j)).sum =
            (xs.map (fun t => t.2.2 * (((t.1.val : ℝ) + (t.2.1.val : ℝ)) / 2))).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons t xs ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
          congr 1; rw [← Finset.mul_sum, sum_halfPairInd]
      exact hswap LR
    rw [havg]
    have hlb : (LR.map (fun t => t.2.2)).sum * (((best.1.val : ℝ) + (best.2.val : ℝ)) / 2) ≤
        (LR.map (fun t => t.2.2 * (((t.1.val : ℝ) + (t.2.1.val : ℝ)) / 2))).sum := by
      have haux : ∀ xs : List (Fin (n + 1) × Fin (n + 1) × ℝ),
          (∀ t ∈ xs, 0 < t.2.2 ∧
            ((best.1.val : ℝ) + (best.2.val : ℝ)) / 2 ≤ ((t.1.val : ℝ) + (t.2.1.val : ℝ)) / 2) →
          (xs.map (fun t => t.2.2)).sum * (((best.1.val : ℝ) + (best.2.val : ℝ)) / 2) ≤
            (xs.map (fun t => t.2.2 * (((t.1.val : ℝ) + (t.2.1.val : ℝ)) / 2))).sum := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hall
          simp only [List.map_cons, List.sum_cons, add_mul]
          have hx := hall x (List.mem_cons_self ..)
          have h1 : x.2.2 * (((best.1.val : ℝ) + (best.2.val : ℝ)) / 2) ≤
              x.2.2 * (((x.1.val : ℝ) + (x.2.1.val : ℝ)) / 2) :=
            mul_le_mul_of_nonneg_left hx.2 (le_of_lt hx.1)
          have h2 := ih fun u hu => hall u (List.mem_cons_of_mem x hu)
          linarith
      refine haux LR fun t ht => ⟨(hLR_val t ht).2, ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      have hle_nat := hmin_all u hu
      have hle_real : (best.1.val : ℝ) + (best.2.val : ℝ) ≤ (u.1.val : ℝ) + (u.2.1.val : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    rw [hLR_sum, one_mul] at hlb
    exact hlb
  have hexact : ((best.1.val : ℝ) + (best.2.val : ℝ)) / 2 = tauStarUnweighted S := by
    obtain ⟨tNat, htNat⟩ := two_mul_tauStarUnweighted_eq_nat hS_dim2
    have hge' : (tNat : ℝ) ≤ (best.1.val : ℝ) + (best.2.val : ℝ) := by
      rw [F.finrank_eq best.1, F.finrank_eq best.2] at hge
      linarith
    have hlt' : (best.1.val : ℝ) + (best.2.val : ℝ) < (tNat : ℝ) + 1 := by
      have h3 : ((1 / 3 : ℚ) : ℝ) = 1 / 3 := by norm_num
      rw [h3] at hobj_le
      linarith
    have hge_n : tNat ≤ best.1.val + best.2.val := by exact_mod_cast hge'
    have hlt_n : best.1.val + best.2.val < tNat + 1 := by exact_mod_cast hlt'
    have heq_n : best.1.val + best.2.val = tNat := by omega
    have heq_r : (best.1.val : ℝ) + (best.2.val : ℝ) = (tNat : ℝ) := by exact_mod_cast heq_n
    linarith
  have hres_eq : evalRAM (optTwoCoverProg S_mat) =
      (vp.1, best.1, best.2, ((best.1.val : ℚ) + (best.2.val : ℚ)) / 2) := by
    unfold optTwoCoverProg
    simp only [evalRAM_bind, evalRAM_doAddQ, evalRAM_doDivQ, evalRAM_pure]
    rfl
  refine ⟨by rw [hres_eq]; exact hV, ?_, ?_, ?_, ?_⟩
  · have hF_eq : CompleteFlag.ofBasis (basisOfMatrix (evalRAM (optTwoCoverProg S_mat)).1
        (by rw [hres_eq]; exact hV)) = F := by
      apply CompleteFlag.ext; funext i
      simp only [CompleteFlag.ofBasis_subspace, Module.Basis.flag, F]
      congr 2; funext j r; simp [basisOfMatrix_apply, hres_eq]
    rw [hF_eq, hres_eq]
    exact hcov_best
  · have hF_eq : CompleteFlag.ofBasis (basisOfMatrix (evalRAM (optTwoCoverProg S_mat)).1
        (by rw [hres_eq]; exact hV)) = F := by
      apply CompleteFlag.ext; funext i
      simp only [CompleteFlag.ofBasis_subspace, Module.Basis.flag, F]
      congr 2; funext j r; simp [basisOfMatrix_apply, hres_eq]
    rw [hF_eq, hres_eq, F.finrank_eq best.1, F.finrank_eq best.2]
    exact hexact
  · rw [hres_eq]
    push_cast
    exact hexact
  · intro hn1 hm1
    have h1 := hops_approx hn1 hm1
    have h3 : (((1 / 3 : ℚ) : ℝ)⁻¹) ^ 2 = 9 := by norm_num
    rw [h3] at h1
    have happrox_nat : totalOps (approxHittingSubspaceProg S_mat (1 / 3)) ≤
        270000 * n ^ 5 * m ^ 3 + 1 := by
      have h1' : (totalOps (approxHittingSubspaceProg S_mat (1 / 3)) : ℝ) ≤
          ((270000 * n ^ 5 * m ^ 3 + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h1'
    rw [totalOps_eq_fieldOps_add_ratOps]
    unfold optTwoCoverProg
    simp only [fieldOps_bind, fieldOps_twoCoverDecompProg, fieldOps_doAddQ, fieldOps_doDivQ,
      fieldOps_pure, add_zero, ratOps_bind, ratOps_doAddQ, ratOps_doDivQ, ratOps_pure]
    have htot_app : fieldOps (approxHittingSubspaceProg S_mat (1 / 3)) +
        ratOps (approxHittingSubspaceProg S_mat (1 / 3)) =
        totalOps (approxHittingSubspaceProg S_mat (1 / 3)) :=
      (totalOps_eq_fieldOps_add_ratOps _).symm
    have hdec := ratOps_twoCoverDecompProg_le (K := K)
      (evalRAM (approxHittingSubspaceProg S_mat (1 / 3))).2
    have htail : 3 * n ^ 2 + 7 * n + 5 ≤ 15 * n ^ 5 * m ^ 3 := by
      have hn2 : n ^ 2 ≤ n ^ 5 := Nat.pow_le_pow_right hn1 (by omega)
      have hn1' : n ≤ n ^ 5 := by
        simpa using Nat.pow_le_pow_right hn1 (show 1 ≤ 5 by omega)
      have h1_le : 1 ≤ n ^ 5 := Nat.one_le_pow _ _ hn1
      have hm3 : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm1
      have hprod : n ^ 5 ≤ n ^ 5 * m ^ 3 := Nat.le_mul_of_pos_right _ hm3
      have h15 : 15 * n ^ 5 * m ^ 3 = 15 * (n ^ 5 * m ^ 3) := by ring
      omega
    have h270 : 270000 * n ^ 5 * m ^ 3 + 15 * n ^ 5 * m ^ 3 ≤ 270016 * n ^ 5 * m ^ 3 := by
      have h1 : 270000 * n ^ 5 * m ^ 3 + 15 * n ^ 5 * m ^ 3 = 270015 * (n ^ 5 * m ^ 3) := by ring
      have h2 : 270016 * n ^ 5 * m ^ 3 = 270016 * (n ^ 5 * m ^ 3) := by ring
      omega
    omega

end OptimalTwoCoverAlgorithm

end Papers.arxiv_2608_13972
