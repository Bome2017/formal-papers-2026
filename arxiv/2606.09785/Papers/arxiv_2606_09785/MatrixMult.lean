module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2606_09785.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2606_09785.Algorithms

/-!
# Fast Adjacency Matrix Multiplication via Biclique Decompositions (Section 3.2)

Formalization of Section 3.2 of Cardinal–McCarty–Yuditsky (`main.tex:539-574`):
- `bicliqueMatVecTimeM`: the exact `O(s)`-time matrix-vector multiplication algorithm from
  `fig:pythonmult` (`main.tex:560-568`), proved to run in `2 * bicliqueCoverSize ℬ` ticks and to
  compute `G.adjMatrix ℝ *ᵥ v` exactly for every biclique decomposition `ℬ`.
- `bicliqueMatMatTimeM`: `n`-column matrix-matrix multiplication in `2 * n * bicliqueCoverSize ℬ`
  ticks, computing `G.adjMatrix ℝ * P` exactly.
- **Theorem `thm:mult`** (`fastAdjMatrixMulAlg`, `fastAdjMatrixMul_timeM`): randomized algorithm
  computing `G.adjMatrix ℝ * P` in time `O(n ^ 2 * (log n) ^ 2)` with failure probability at most
  `1 / n` on every `n`-vertex graph (`n ≥ 2`) of linear neighborhood complexity.
- Remark (`main.tex:573`, `fastAdjMatrixMul_almostLinear_timeM`): on graph classes of almost-linear
  neighborhood complexity, the same algorithm runs in time `O(n ^ (2 + ε))` for every `ε > 0`.
-/

namespace Papers.arxiv_2606_09785

public section

section MatrixMultiplication

open Cslib.Algorithms.Lean
open scoped Matrix

/-! ### 1. Deterministic `O(s)` Matrix–Vector Multiplication (`fig:pythonmult`) -/

private def sumListTimeM {n : ℕ} (l : List (Fin n)) (v : Fin n → ℝ) (acc : ℝ) : TimeM ℕ ℝ :=
  match l with
  | [] => pure acc
  | j :: rest => do
      TimeM.tick 1
      sumListTimeM rest v (acc + v j)

private lemma sumListTimeM_ret {n : ℕ} (l : List (Fin n)) (v : Fin n → ℝ) (acc : ℝ) :
    (sumListTimeM l v acc).ret = acc + (l.map v).sum := by
  induction l generalizing acc with
  | nil => simp [sumListTimeM]
  | cons j rest ih =>
    simp only [sumListTimeM, TimeM.ret_bind, ih, List.map_cons, List.sum_cons]
    ring

private lemma sumListTimeM_time {n : ℕ} (l : List (Fin n)) (v : Fin n → ℝ) (acc : ℝ) :
    (sumListTimeM l v acc).time = l.length := by
  induction l generalizing acc with
  | nil => simp [sumListTimeM]
  | cons j rest ih =>
    simp only [sumListTimeM, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private def addListTimeM {n : ℕ} (l : List (Fin n)) (c : ℝ) (acc : Fin n → ℝ) :
    TimeM ℕ (Fin n → ℝ) :=
  match l with
  | [] => pure acc
  | j :: rest => do
      TimeM.tick 1
      addListTimeM rest c (Function.update acc j (acc j + c))

private lemma addListTimeM_ret {n : ℕ} {l : List (Fin n)} (hnd : l.Nodup) (c : ℝ)
    (acc : Fin n → ℝ) (i : Fin n) :
    (addListTimeM l c acc).ret i = acc i + if i ∈ l then c else 0 := by
  induction l generalizing acc with
  | nil => simp [addListTimeM]
  | cons j rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [addListTimeM, TimeM.ret_bind, ih hnd.2]
    by_cases hij : i = j
    · subst hij
      simp [Function.update_self, hnd.1]
    · simp [hij]

private lemma addListTimeM_time {n : ℕ} (l : List (Fin n)) (c : ℝ) (acc : Fin n → ℝ) :
    (addListTimeM l c acc).time = l.length := by
  induction l generalizing acc with
  | nil => simp [addListTimeM]
  | cons j rest ih =>
    simp only [addListTimeM, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private lemma sum_finset_eq_sort_map_sum {n : ℕ} (S : Finset (Fin n)) (v : Fin n → ℝ) :
    ((S.sort (· ≤ ·)).map v).sum = ∑ j ∈ S, v j := by
  have hperm : (S.sort (· ≤ ·) : Multiset (Fin n)) = S.val := Finset.sort_eq S (· ≤ ·)
  rw [← Multiset.sum_coe, ← Multiset.map_coe, hperm]
  rfl

private def bicliqueMatVecStep {n : ℕ} {G : SimpleGraph (Fin n)} (B : Biclique G)
    (v acc : Fin n → ℝ) : TimeM ℕ (Fin n → ℝ) := do
  let sL ← sumListTimeM (B.left.sort (· ≤ ·)) v 0
  let acc1 ← addListTimeM (B.right.sort (· ≤ ·)) sL acc
  let sR ← sumListTimeM (B.right.sort (· ≤ ·)) v 0
  addListTimeM (B.left.sort (· ≤ ·)) sR acc1

private def bicliqueMatVecLoop {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (v acc : Fin n → ℝ) : TimeM ℕ (Fin n → ℝ) :=
  match ℬ with
  | [] => pure acc
  | B :: rest => do
      let acc' ← bicliqueMatVecStep B v acc
      bicliqueMatVecLoop rest v acc'

/-- Multiply the adjacency matrix of `G` by a vector `v : Fin n → ℝ` using a biclique decomposition
`ℬ` (`fig:pythonmult`, `main.tex:555-568`). Runs in exactly `2 * bicliqueCoverSize ℬ` ticks. -/
def bicliqueMatVecTimeM {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (v : Fin n → ℝ) : TimeM ℕ (Fin n → ℝ) :=
  bicliqueMatVecLoop ℬ v (fun _ ↦ 0)

private lemma biclique_size_eq_card_add {n : ℕ} {G : SimpleGraph (Fin n)} (B : Biclique G) :
    B.size = B.left.card + B.right.card := by
  rw [← B.card_vertices]
  have hEq : B.vertices = B.left ∪ B.right := by ext v; simp
  rw [hEq, Finset.card_union_of_disjoint B.disjoint]

/-- Exact tick count of `bicliqueMatVecTimeM`: `2 * bicliqueCoverSize ℬ`. -/
theorem bicliqueMatVecTimeM_time {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (v : Fin n → ℝ) :
    (bicliqueMatVecTimeM ℬ v).time = 2 * bicliqueCoverSize ℬ := by
  have hloop : ∀ (L : List (Biclique G)) (acc : Fin n → ℝ),
      (bicliqueMatVecLoop L v acc).time = 2 * bicliqueCoverSize L := by
    intro L
    induction L with
    | nil => intro acc; simp [bicliqueMatVecLoop]
    | cons B rest ih =>
      intro acc
      simp only [bicliqueMatVecLoop, bicliqueMatVecStep, TimeM.time_bind, sumListTimeM_time,
        addListTimeM_time, Finset.length_sort, ih, bicliqueCoverSize_cons,
        biclique_size_eq_card_add]
      omega
  exact hloop ℬ (fun _ ↦ 0)

private lemma bicliqueMatVecStep_ret {n : ℕ} {G : SimpleGraph (Fin n)} (B : Biclique G)
    (v acc : Fin n → ℝ) (i : Fin n) :
    (bicliqueMatVecStep B v acc).ret i =
      acc i + ∑ j : Fin n, (if B.CoversEdge i j then (1 : ℝ) else 0) * v j := by
  have hndL : (B.left.sort (· ≤ ·)).Nodup := Finset.sort_nodup B.left (· ≤ ·)
  have hndR : (B.right.sort (· ≤ ·)).Nodup := Finset.sort_nodup B.right (· ≤ ·)
  simp only [bicliqueMatVecStep, TimeM.ret_bind, sumListTimeM_ret, addListTimeM_ret hndR,
    addListTimeM_ret hndL, zero_add, sum_finset_eq_sort_map_sum, Finset.mem_sort]
  rw [add_assoc]
  congr 1
  have hLR : (if i ∈ B.right then ∑ j ∈ B.left, v j else 0) =
      ∑ j : Fin n, (if j ∈ B.left ∧ i ∈ B.right then (1 : ℝ) else 0) * v j := by
    by_cases hiR : i ∈ B.right
    · simp only [hiR, ↓reduceIte, and_true, one_mul, zero_mul, ite_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    · simp [hiR]
  have hRL : (if i ∈ B.left then ∑ j ∈ B.right, v j else 0) =
      ∑ j : Fin n, (if i ∈ B.left ∧ j ∈ B.right then (1 : ℝ) else 0) * v j := by
    by_cases hiL : i ∈ B.left
    · simp only [hiL, ↓reduceIte, true_and, one_mul, zero_mul, ite_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    · simp [hiL]
  rw [hLR, hRL, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : i ∈ B.left ∧ j ∈ B.right
  · have h2 : ¬ (j ∈ B.left ∧ i ∈ B.right) := fun h ↦
      Finset.disjoint_left.mp B.disjoint h1.1 h.2
    have hcov : B.CoversEdge i j := (B.coversEdge_iff i j).mpr (Or.inl h1)
    simp [h1, h2, hcov]
  · by_cases h2 : j ∈ B.left ∧ i ∈ B.right
    · have hcov : B.CoversEdge i j := (B.coversEdge_iff i j).mpr (Or.inr h2)
      simp [h1, h2, hcov]
    · have hcov : ¬ B.CoversEdge i j := by
        rw [B.coversEdge_iff]; tauto
      simp [h1, h2, hcov]

/-- Correctness of `bicliqueMatVecTimeM`: for any biclique decomposition `ℬ` of `G`,
`(bicliqueMatVecTimeM ℬ v).ret = G.adjMatrix ℝ *ᵥ v`. -/
theorem bicliqueMatVecTimeM_ret {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {ℬ : List (Biclique G)} (hdec : IsBicliqueDecomposition ℬ) (v : Fin n → ℝ) :
    (bicliqueMatVecTimeM ℬ v).ret = G.adjMatrix ℝ *ᵥ v := by
  have hloop : ∀ (L : List (Biclique G)) (acc : Fin n → ℝ) (i : Fin n),
      (bicliqueMatVecLoop L v acc).ret i =
        acc i + ∑ j : Fin n, ((L.countP fun B ↦ decide (B.CoversEdge i j) : ℕ) : ℝ) * v j := by
    intro L
    induction L with
    | nil => intro acc i; simp [bicliqueMatVecLoop]
    | cons B rest ih =>
      intro acc i
      simp only [bicliqueMatVecLoop, TimeM.ret_bind, ih, bicliqueMatVecStep_ret, List.countP_cons]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hcov : B.CoversEdge i j
      · simp [hcov]; ring
      · simp [hcov]
  funext i
  rw [bicliqueMatVecTimeM, hloop ℬ (fun _ ↦ 0) i, zero_add]
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : G.Adj i j
  · have hcnt := (isBicliqueDecomposition_iff ℬ).mp hdec hadj
    simp [hadj, hcnt]
  · have hcnt : ℬ.countP (fun B ↦ decide (B.CoversEdge i j)) = 0 := by
      rw [List.countP_eq_zero]
      intro B _ hcov
      exact hadj (B.adj_of_coversEdge (of_decide_eq_true hcov))
    simp [hadj, hcnt]

/-! ### 2. Matrix–Matrix Multiplication and Theorem `thm:mult` -/

private def bicliqueMatMatLoop {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (P : Matrix (Fin n) (Fin n) ℝ) (cols : List (Fin n)) (acc : Matrix (Fin n) (Fin n) ℝ) :
    TimeM ℕ (Matrix (Fin n) (Fin n) ℝ) :=
  match cols with
  | [] => pure acc
  | k :: rest => do
      let colVec ← bicliqueMatVecTimeM ℬ (fun i ↦ P i k)
      let acc' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if j = k then colVec i else acc i j
      bicliqueMatMatLoop ℬ P rest acc'

/-- Multiply `G.adjMatrix ℝ` by an arbitrary `n × n` real matrix `P` by invoking
`bicliqueMatVecTimeM` on each of the `n` columns of `P` (`main.tex:555-557`). -/
def bicliqueMatMatTimeM {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (P : Matrix (Fin n) (Fin n) ℝ) : TimeM ℕ (Matrix (Fin n) (Fin n) ℝ) :=
  bicliqueMatMatLoop ℬ P (List.finRange n) 0

/-- Exact tick count of `bicliqueMatMatTimeM`: `2 * n * bicliqueCoverSize ℬ`. -/
theorem bicliqueMatMatTimeM_time {n : ℕ} {G : SimpleGraph (Fin n)} (ℬ : List (Biclique G))
    (P : Matrix (Fin n) (Fin n) ℝ) :
    (bicliqueMatMatTimeM ℬ P).time = 2 * n * bicliqueCoverSize ℬ := by
  have hloop : ∀ (cols : List (Fin n)) (acc : Matrix (Fin n) (Fin n) ℝ),
      (bicliqueMatMatLoop ℬ P cols acc).time = cols.length * (2 * bicliqueCoverSize ℬ) := by
    intro cols
    induction cols with
    | nil => intro acc; simp [bicliqueMatMatLoop]
    | cons k rest ih =>
      intro acc
      simp only [bicliqueMatMatLoop, TimeM.time_bind, bicliqueMatVecTimeM_time, List.length_cons]
      have hih := ih (Matrix.of fun i j ↦
        if j = k then (bicliqueMatVecTimeM ℬ (fun r ↦ P r k)).ret i else acc i j)
      rw [hih]
      ring
  rw [bicliqueMatMatTimeM, hloop, List.length_finRange]
  ring

/-- Correctness of `bicliqueMatMatTimeM`: for any biclique decomposition `ℬ` of `G`,
`(bicliqueMatMatTimeM ℬ P).ret = G.adjMatrix ℝ * P`. -/
theorem bicliqueMatMatTimeM_ret {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {ℬ : List (Biclique G)} (hdec : IsBicliqueDecomposition ℬ) (P : Matrix (Fin n) (Fin n) ℝ) :
    (bicliqueMatMatTimeM ℬ P).ret = G.adjMatrix ℝ * P := by
  have hloop : ∀ (cols : List (Fin n)) (acc : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
      (bicliqueMatMatLoop ℬ P cols acc).ret i j =
        if j ∈ cols then (G.adjMatrix ℝ * P) i j else acc i j := by
    intro cols
    induction cols with
    | nil => intro acc i j; simp [bicliqueMatMatLoop]
    | cons k rest ih =>
      intro acc i j
      simp only [bicliqueMatMatLoop, TimeM.ret_bind]
      have hih := ih (Matrix.of fun r c ↦
        if c = k then (bicliqueMatVecTimeM ℬ (fun t ↦ P t k)).ret r else acc r c) i j
      rw [hih]
      by_cases hjr : j ∈ rest
      · simp [hjr]
      · by_cases hjk : j = k
        · subst hjk
          simp only [hjr, ↓reduceIte, List.mem_cons, true_or, Matrix.of_apply]
          have hvec := congrFun (bicliqueMatVecTimeM_ret hdec (fun r ↦ P r j)) i
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hvec
        · simp [hjr, hjk]
  ext i j
  rw [bicliqueMatMatTimeM, hloop]
  simp [List.mem_finRange]

/-- The randomized fast adjacency-matrix multiplication algorithm (`main.tex:546-557`):
first runs `bicliqueDecompAlg G` (`O(n ^ 2 * log n)` time), then executes `bicliqueMatMatTimeM`
on the resulting biclique decomposition. -/
noncomputable def fastAdjMatrixMulAlg {n : ℕ} (G : SimpleGraph (Fin n))
    (P : Matrix (Fin n) (Fin n) ℝ) : PMF (TimeM ℕ (Matrix (Fin n) (Fin n) ℝ)) :=
  (bicliqueDecompAlg G).map fun m ↦ m >>= fun ℬ ↦ bicliqueMatMatTimeM ℬ P

private lemma pmf_map_toOuterMeasure_le {α β : Type*} (p : PMF α) (f : α → β)
    (S : Set β) (T : Set α) (h : ∀ a ∈ p.support, a ∉ T → f a ∉ S) :
    (p.map f).toOuterMeasure S ≤ p.toOuterMeasure T := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have hrew : ∀ b : β, Set.indicator S (p.map f) b =
      ∑' a, if b = f a then Set.indicator (f ⁻¹' S) p a else 0 := fun b ↦ by
    rw [Set.indicator_apply, PMF.map_apply]
    split_ifs with hb
    · refine tsum_congr fun a ↦ ?_
      split_ifs with heq
      · subst heq; exact (Set.indicator_of_mem (show a ∈ f ⁻¹' S from hb) p).symm
      · rfl
    · symm
      refine tsum_eq_zero_iff.mpr fun a ↦ ?_
      split_ifs with heq
      · subst heq; exact Set.indicator_of_notMem (show a ∉ f ⁻¹' S from hb) p
      · rfl
  simp_rw [hrew]
  rw [tsum_comm]
  simp_rw [tsum_ite_eq]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · by_cases hT : a ∈ T
    · rw [Set.indicator_of_mem hT]; exact Set.indicator_le_self _ _ _
    · rw [Set.indicator_of_notMem (show a ∉ f ⁻¹' S from h a ha hT)]; exact zero_le
  · have hz : p a = 0 := not_not.mp ((PMF.mem_support_iff p a).not.mp ha)
    simp only [Set.indicator, hz]; split_ifs <;> exact le_rfl

/-- **Theorem `thm:mult`** (`main.tex:546-549`):
for any `c > 0`, there exists `C > 0` such that on every `n`-vertex graph `G` (`n ≥ 2`) with
linear neighborhood complexity `η_G(m) ≤ c * m` and any real matrix `P : Matrix (Fin n) (Fin n) ℝ`,
the randomized algorithm `fastAdjMatrixMulAlg G P` computes the exact product `G.adjMatrix ℝ * P`
in time at most `C * n ^ 2 * (log n) ^ 2` with failure probability at most `1 / n`. -/
theorem fastAdjMatrixMul_timeM {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : Matrix (Fin n) (Fin n) ℝ),
        HasLinearNeighborhoodComplexity G c →
        (fastAdjMatrixMulAlg G P).toOuterMeasure
          {m | ¬ (m.ret = G.adjMatrix ℝ * P ∧
            (m.time : ℝ) ≤ C * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)} ≤
          ENNReal.ofReal (1 / (n : ℝ)) := by
  obtain ⟨C_time, C_size, hCt, hCs, hmain⟩ := main_bicliqueDecomp_linear_timeM hc
  refine ⟨2 * C_time + 2 * C_size, by positivity, fun {n} hn G _ P hlin ↦ ?_⟩
  obtain ⟨htime, hprob⟩ := hmain hn G hlin
  refine (pmf_map_toOuterMeasure_le (bicliqueDecompAlg G)
      (fun m ↦ m >>= fun ℬ ↦ bicliqueMatMatTimeM ℬ P) _ _ fun m₀ hsupp hgood ↦ ?_).trans hprob
  simp only [Set.mem_ofPred_eq, not_not] at hgood ⊢
  refine ⟨?_, ?_⟩
  · simp only [TimeM.ret_bind]
    exact bicliqueMatMatTimeM_ret hgood.1 P
  · have ht0 := htime m₀ hsupp
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
      hlog2.trans (Real.log_le_log (by positivity) (by exact_mod_cast hn))
    have ht_f : (((m₀ >>= fun ℬ ↦ bicliqueMatMatTimeM ℬ P).time : ℕ) : ℝ) = (m₀.time : ℝ) +
        2 * (n : ℝ) * (bicliqueCoverSize m₀.ret : ℝ) := by
      simp only [TimeM.time_bind, bicliqueMatMatTimeM_time]
      push_cast; ring
    rw [ht_f]
    have hstep1 : (m₀.time : ℝ) ≤ 2 * C_time * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      have : C_time * (n : ℝ) ^ 2 * Real.log (n : ℝ) ≤
          2 * C_time * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by nlinarith
      exact ht0.trans this
    have hstep2 : 2 * (n : ℝ) * (bicliqueCoverSize m₀.ret : ℝ) ≤
        2 * C_size * (n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hgood.2 (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      linarith
    linarith

/-- Almost-linear neighborhood complexity remark (`main.tex:573`):
for any graph class of almost-linear neighborhood complexity (`η_G(m) ≤ c(δ) * m ^ (1 + δ)` for all
`δ > 0`), for every `ε > 0` there exists `C > 0` such that `fastAdjMatrixMulAlg G P` computes
`G.adjMatrix ℝ * P` in time `≤ C * n ^ (2 + ε)` with failure probability at most `1 / n`. -/
theorem fastAdjMatrixMul_almostLinear_timeM
    {Class : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (halm : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)), Class G →
        HasPolyNeighborhoodComplexity G c (1 + δ)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : Matrix (Fin n) (Fin n) ℝ),
        Class G →
        (fastAdjMatrixMulAlg G P).toOuterMeasure
          {m | ¬ (m.ret = G.adjMatrix ℝ * P ∧
            (m.time : ℝ) ≤ C * (n : ℝ) ^ (2 + ε))} ≤
          ENNReal.ofReal (1 / (n : ℝ)) := by
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨c, hc, hClass⟩ := halm δ hδ
  obtain ⟨C_time, C_size, hCt, hCs, hmain⟩ :=
    main_bicliqueDecomp_poly_timeM hc (by linarith : 1 < 1 + δ)
  let α : ℝ := ε - (1 - 1 / (1 + δ))
  have hα_pos : 0 < α := by
    have h1 : 1 - 1 / (1 + δ) = δ / (1 + δ) := by field_simp; ring
    have h2 : δ / (1 + δ) < δ := by
      rw [div_lt_iff₀ (by linarith : 0 < 1 + δ)]; nlinarith
    simp only [α, h1]; linarith [show δ = ε / 2 from rfl]
  let C : ℝ := C_time * (1 / ε) + 2 * C_size * (1 / α)
  refine ⟨C, by positivity, fun {n} hn G _ P hG ↦ ?_⟩
  obtain ⟨htime, hprob⟩ := hmain hn G (hClass G hG)
  refine (pmf_map_toOuterMeasure_le (bicliqueDecompAlg G)
      (fun m ↦ m >>= fun ℬ ↦ bicliqueMatMatTimeM ℬ P) _ _ fun m₀ hsupp hgood ↦ ?_).trans hprob
  simp only [Set.mem_ofPred_eq, not_not] at hgood ⊢
  refine ⟨?_, ?_⟩
  · simp only [TimeM.ret_bind]
    exact bicliqueMatMatTimeM_ret hgood.1 P
  · have ht0 := htime m₀ hsupp
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_ε : Real.log (n : ℝ) ≤ (1 / ε) * (n : ℝ) ^ ε := by
      have hsub : Real.log ((n : ℝ) ^ ε) ≤ (n : ℝ) ^ ε - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ε)
      rw [Real.log_rpow hn_pos] at hsub
      have : ε * Real.log (n : ℝ) ≤ (n : ℝ) ^ ε := by linarith
      rw [one_div_mul_eq_div, le_div_iff₀ hε]
      linarith
    have hlog_α : Real.log (n : ℝ) ≤ (1 / α) * (n : ℝ) ^ α := by
      have hsub : Real.log ((n : ℝ) ^ α) ≤ (n : ℝ) ^ α - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos α)
      rw [Real.log_rpow hn_pos] at hsub
      have : α * Real.log (n : ℝ) ≤ (n : ℝ) ^ α := by linarith
      rw [one_div_mul_eq_div, le_div_iff₀ hα_pos]
      linarith
    have ht_f : (((m₀ >>= fun ℬ ↦ bicliqueMatMatTimeM ℬ P).time : ℕ) : ℝ) = (m₀.time : ℝ) +
        2 * (n : ℝ) * (bicliqueCoverSize m₀.ret : ℝ) := by
      simp only [TimeM.time_bind, bicliqueMatMatTimeM_time]
      push_cast; ring
    rw [ht_f]
    have hpow1 : (n : ℝ) ^ 2 * (n : ℝ) ^ ε = (n : ℝ) ^ (2 + ε) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
    have hpow2 : (n : ℝ) * (n : ℝ) ^ (2 - 1 / (1 + δ)) * (n : ℝ) ^ α =
        (n : ℝ) ^ (2 + ε) := by
      calc (n : ℝ) * (n : ℝ) ^ (2 - 1 / (1 + δ)) * (n : ℝ) ^ α
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 - 1 / (1 + δ)) * (n : ℝ) ^ α := by
              rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + (2 - 1 / (1 + δ)) + α) := by
              rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (2 + ε) := by congr 1; simp only [α]; ring
    have hs1 : (m₀.time : ℝ) ≤ C_time * (1 / ε) * (n : ℝ) ^ (2 + ε) := by
      calc (m₀.time : ℝ) ≤ C_time * (n : ℝ) ^ 2 * Real.log (n : ℝ) := ht0
        _ ≤ C_time * (n : ℝ) ^ 2 * ((1 / ε) * (n : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_left hlog_ε (by positivity)
        _ = C_time * (1 / ε) * ((n : ℝ) ^ 2 * (n : ℝ) ^ ε) := by ring
        _ = C_time * (1 / ε) * (n : ℝ) ^ (2 + ε) := by rw [hpow1]
    have hs2 : 2 * (n : ℝ) * (bicliqueCoverSize m₀.ret : ℝ) ≤
        2 * C_size * (1 / α) * (n : ℝ) ^ (2 + ε) := by
      calc 2 * (n : ℝ) * (bicliqueCoverSize m₀.ret : ℝ)
          ≤ 2 * (n : ℝ) * (C_size * (n : ℝ) ^ (2 - 1 / (1 + δ)) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hgood.2 (by positivity)
        _ ≤ 2 * (n : ℝ) * (C_size * (n : ℝ) ^ (2 - 1 / (1 + δ)) *
              ((1 / α) * (n : ℝ) ^ α)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog_α (by positivity)) (by positivity)
        _ = 2 * C_size * (1 / α) *
              ((n : ℝ) * (n : ℝ) ^ (2 - 1 / (1 + δ)) * (n : ℝ) ^ α) := by ring
        _ = 2 * C_size * (1 / α) * (n : ℝ) ^ (2 + ε) := by rw [hpow2]
    have hC_eq : C * (n : ℝ) ^ (2 + ε) =
        C_time * (1 / ε) * (n : ℝ) ^ (2 + ε) +
          2 * C_size * (1 / α) * (n : ℝ) ^ (2 + ε) := by simp only [C]; ring
    linarith

end MatrixMultiplication

end

end Papers.arxiv_2606_09785
