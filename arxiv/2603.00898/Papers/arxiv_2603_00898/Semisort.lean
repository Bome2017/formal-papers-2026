module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "High
   Probability Work Efficient Parallel Algorithms", arXiv:2603.00898,
   https://arxiv.org/abs/2603.00898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00898.SemisortLight
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.PiLex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Probability Work-Efficient Parallel Semisort and Integer Sort (Section 3)

This module assembles the complete Algorithm 1 and proves the headline results of Section 3 of
Hutton and Melrod, *High Probability Work Efficient Parallel Algorithms* (`arXiv:2603.00898`,
`main.tex:518-632, 772-840`):

* **Algorithm 1 (`parallelSemisortAlg`)**: genuine `RandParAlg (List Record)` combining Phase 1
  Bernoulli sampling (`samplePMF`), sample sorting (`parMergeSort`), heavy/light partitioning,
  Phase 2 heavy and light randomized placement (`placementProcess` on `heavyPlacementInstance` and
  `lightPlacementInstance`), Phase 3 local semisorting using 2-universal Carter–Wegman hashing
  (`exists_twoUniversalHash_fin`), geometric rehash attempts (`shiftedGeometricPMF`), and
  `parRadixSort`, and Step 7 segment packing.
* **Theorem 3.1 (`thm:main`, `main.tex:522-525, 775-817`)**: `parallelSemisortAlg` ALWAYS outputs
  a valid semisorted permutation (`r.val.Perm A ∧ IsSemisorted key r.val`) and runs in `O(n)` work
  and `O((log n)^5)` depth with probability at least `1 - n^(-γ)`.

## Main definitions

* `Papers.arxiv_2603_00898.semisortBucketBits` / `semisortSampleProb`: concrete parameter
  schedules `B = 2^w = Θ(n / log^2 n)` and `p_s = 1 / log n`.
* `Papers.arxiv_2603_00898.assembleSemisortOutput`: deterministic segment assembly from heavy
  keys and locally radix-sorted light buckets.
* `Papers.arxiv_2603_00898.parallelSemisortAlg`: full Algorithm 1 as a `RandParAlg (List Record)`.

## Main results

* `Papers.arxiv_2603_00898.assembleSemisortOutput_perm` /
  `Papers.arxiv_2603_00898.assembleSemisortOutput_isSemisorted`.
* `Papers.arxiv_2603_00898.parallel_semisort_whp` (`thm:main`, `main.tex:522-525`).
-/

public section

universe u v

namespace Papers.arxiv_2603_00898

open Cslib.Probability MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal unitInterval

/-! ### Concrete Parameter Schedule (`main.tex:540-551`) -/

/-- Number of bit-width bits `w` giving `B = 2^w = Θ(n / log^2 n)` light buckets
(`main.tex:543-546`). -/
noncomputable def semisortBucketBits (n : ℕ) : ℕ :=
  Nat.clog 2 (max 1 (Nat.floor ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)))

/-- Canonical sampling probability `p_s = min 1 (1 / log n) ∈ [0, 1]` (`main.tex:541`). -/
noncomputable def semisortSampleProb (n : ℕ) : I :=
  if h : 3 ≤ n then
    ⟨1 / Real.log (n : ℝ), by
      have hn : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      have hlog : 1 < Real.log (n : ℝ) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1)
              (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
      positivity,
     by
      have hn : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      have hlog : 1 < Real.log (n : ℝ) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1)
              (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
      rw [div_le_one (by linarith)]; exact hlog.le⟩
  else 1

/-- For `n ≥ 3`, `(semisortSampleProb n : ℝ) = 1 / Real.log n`. -/
theorem semisortSampleProb_coe {n : ℕ} (hn : 3 ≤ n) :
    (semisortSampleProb n : ℝ) = 1 / Real.log (n : ℝ) := by
  simp [semisortSampleProb, hn]

/-- For `n ≥ 8` with `2 * (log n)^2 ≤ n`,
`(1/2) * n / (log n)^2 ≤ 2^(semisortBucketBits n) ≤ 2 * n / (log n)^2 ≤ n`. -/
theorem semisortBucketBits_bounds {n : ℕ} (hn : 8 ≤ n)
    (hquad : 2 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ)) :
    (1 / 2 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ ((2 ^ semisortBucketBits n : ℕ) : ℝ) ∧
    ((2 ^ semisortBucketBits n : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ∧
    2 ^ semisortBucketBits n ≤ n := by
  have hn_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h := Real.log_le_log (Real.exp_pos _) this
    rwa [Real.log_exp] at h
  have hlog_ge32 : (3 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      have : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hle : Real.log (8 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_r
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hq_ge2 : 2 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]; linarith
  set q := Nat.floor ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)
  have hq_nat_ge2 : 2 ≤ q := Nat.le_floor hq_ge2
  have hmax_eq : max 1 q = q := max_eq_right (by omega)
  have hw_eq : semisortBucketBits n = Nat.clog 2 q := by
    unfold semisortBucketBits; rw [hmax_eq]
  have hlo_nat : q ≤ 2 ^ semisortBucketBits n := by
    rw [hw_eq]; exact Nat.le_pow_clog (by norm_num) q
  have hhi_nat : 2 ^ semisortBucketBits n ≤ 2 * q := by
    rw [hw_eq]
    have hpos : 1 ≤ Nat.clog 2 q := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 2 ^ (Nat.clog 2 q - 1) < q :=
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < q)
    have hpow : 2 ^ Nat.clog 2 q = 2 * 2 ^ (Nat.clog 2 q - 1) := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos hpos, pow_succ, mul_comm]
      rfl
    omega
  have hq_gt : (n : ℝ) / (Real.log (n : ℝ)) ^ 2 - 1 < (q : ℝ) := by
    linarith [Nat.lt_floor_add_one ((n : ℝ) / (Real.log (n : ℝ)) ^ 2)]
  have hq_le : (q : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := Nat.floor_le (by positivity)
  have h1 : (1 / 2 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤
    ((2 ^ semisortBucketBits n : ℕ) : ℝ) := by
    have hlo_r : (q : ℝ) ≤ ((2 ^ semisortBucketBits n : ℕ) : ℝ) := by exact_mod_cast hlo_nat
    have hhalf : (1 / 2 : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) ≤ (q : ℝ) := by linarith
    have halg : (1 / 2 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 =
        (1 / 2 : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by ring
    linarith
  have h2 : ((2 ^ semisortBucketBits n : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    have hhi_r : ((2 ^ semisortBucketBits n : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hhi_nat
    have halg : 2 * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) =
        2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by ring
    linarith
  have h3 : 2 ^ semisortBucketBits n ≤ n := by
    have h2_le_n : 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hlog_pos)]
      have hlog_sq : (9 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      nlinarith
    exact_mod_cast h2.trans h2_le_n
  exact ⟨h1, h2, h3⟩

/-! ### Collision-Free 2-Universal Hash Extraction for Local Semisorting -/

/-- For any nonempty bucket `C_b` of records with keys in a finite type `U` and `K ≥ 3`, the
explicit Carter–Wegman 2-universal family (`exists_twoUniversalHash_fin`) yields a collision-free
hash `g : U → Fin (C_b.length ^ K)` and a per-attempt success probability `p_b ≥ 1 / 2`. -/
theorem exists_collisionFree_twoUniversal {Record U : Type*} [Finite U]
    (key : Record → U) (C_b : List Record) (hm : 1 ≤ C_b.length) {K : ℕ} (hK : 3 ≤ K) :
    ∃ (g : U → Fin (C_b.length ^ K)) (p_b : I),
      Set.InjOn g {u | ∃ r ∈ C_b, key r = u} ∧ (1 / 2 : ℝ) ≤ (p_b : ℝ) := by
  classical
  cases nonempty_fintype U
  let enc := Fintype.equivFin U
  obtain ⟨Seed, _, _, hash, h2u⟩ := exists_twoUniversalHash_fin (Fintype.card U) (C_b.length ^ K)
    (Nat.succ_le_of_lt (pow_pos (by omega : 0 < C_b.length) K))
  let S_enc : Finset (Fin (Fintype.card U)) := (C_b.map (fun r => enc (key r))).toFinset
  have hS_le : S_enc.card ≤ C_b.length := by
    calc S_enc.card ≤ (C_b.map (fun r => enc (key r))).length := List.toFinset_card_le _
      _ = C_b.length := List.length_map _
  have hcol := twoUniversal_collision_prob_le_half hm hK h2u S_enc hS_le
  have hne : ∃ s : Seed, Set.InjOn (hash s) (S_enc : Set (Fin (Fintype.card U))) := by
    by_contra hnone
    push Not at hnone
    have huniv : {s : Seed | ¬Set.InjOn (hash s) (S_enc : Set (Fin (Fintype.card U)))} =
      Set.univ := by
      ext s; simp [hnone s]
    rw [huniv, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)] at hcol
    have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := by
      rw [ENNReal.inv_lt_one]; norm_num
    exact not_lt_of_ge hcol hlt
  obtain ⟨s₀, hs₀⟩ := hne
  refine ⟨fun u => hash s₀ (enc u), halfUnitInterval, ?_, by rw [halfUnitInterval_coe]⟩
  intro u₁ hu₁ u₂ hu₂ heq
  rcases hu₁ with ⟨r₁, hr₁, rfl⟩
  rcases hu₂ with ⟨r₂, hr₂, rfl⟩
  have h1 : enc (key r₁) ∈ (S_enc : Set (Fin (Fintype.card U))) := by
    simp only [SetLike.mem_coe, S_enc, List.mem_toFinset, List.mem_map]
    exact ⟨r₁, hr₁, rfl⟩
  have h2 : enc (key r₂) ∈ (S_enc : Set (Fin (Fintype.card U))) := by
    simp only [SetLike.mem_coe, S_enc, List.mem_toFinset, List.mem_map]
    exact ⟨r₂, hr₂, rfl⟩
  exact enc.injective (hs₀ h1 h2 heq)

/-! ### Deterministic Output Assembly & Functional Correctness -/

/-- Assemble the semisorted output from a list `A` partitioned into heavy and light records by
`isHeavy : U → Bool`, with light bucket map `bucket : U → Fin B` and per-bucket radix-sort hashes
`g : ∀ b : Fin B, U → Fin ((bucketList b).length ^ K)`. -/
def assembleSemisortOutput {Record U : Type*} [DecidableEq U]
    (key : Record → U) (A : List Record) (isHeavy : U → Bool)
    (heavyKeysList : List U) {B : ℕ} (bucket : U → Fin B) (K : ℕ)
    (g : ∀ b : Fin B,
      0 < (A.filter fun r => !isHeavy (key r) && (bucket (key r) == b)).length →
      U → Fin (((A.filter fun r => !isHeavy (key r) && (bucket (key r) == b)).length) ^ K)) :
    List Record :=
  let heavySegs := heavyKeysList.map fun x => A.filter (fun r => isHeavy (key r) && (key r == x))
  let lightSegs := (List.finRange B).map fun b =>
    let C_b := A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b))
    if hm : 0 < C_b.length then
      (parRadixSort C_b.length K hm (fun r => g b hm (key r)) C_b).val
    else []
  heavySegs.flatten ++ lightSegs.flatten

/-- `assembleSemisortOutput` returns a permutation of `A` whenever `heavyKeysList` is duplicate-free
and contains every heavy key appearing in `A`. -/
theorem assembleSemisortOutput_perm {Record U : Type*} [DecidableEq U]
    (key : Record → U) (A : List Record) (isHeavy : U → Bool)
    {heavyKeysList : List U} (hnd : heavyKeysList.Nodup)
    (hcov : ∀ r ∈ A, isHeavy (key r) = true → key r ∈ heavyKeysList)
    {B : ℕ} (bucket : U → Fin B) (K : ℕ)
    (g : ∀ b : Fin B,
      0 < (A.filter fun r => !isHeavy (key r) && (bucket (key r) == b)).length →
      U → Fin (((A.filter fun r => !isHeavy (key r) && (bucket (key r) == b)).length) ^ K)) :
    (assembleSemisortOutput key A isHeavy heavyKeysList bucket K g).Perm A := by
  let H := A.filter (fun r => isHeavy (key r))
  let L := A.filter (fun r => !isHeavy (key r))
  have hpart : (H ++ L).Perm A := by
    rw [← parPartition_val (fun r => isHeavy (key r)) A]
    exact parPartition_perm (fun r => isHeavy (key r)) A
  have hH_perm : (heavyKeysList.map fun x =>
      A.filter (fun r => isHeavy (key r) && (key r == x))).flatten.Perm H := by
    have hfilt : ∀ x : U,
        A.filter (fun r => isHeavy (key r) && (key r == x)) = H.filter (fun r => key r == x) := by
      intro x; simp [H, List.filter_filter, Bool.and_comm]
    simp_rw [hfilt]
    have hgen : ∀ (xs : List U) (M : List Record), xs.Nodup → (∀ r ∈ M, key r ∈ xs) →
        (xs.map fun x => M.filter (fun r => key r == x)).flatten.Perm M := by
      intro xs M hxs hM
      induction M with
      | nil => simp [List.filter_nil]
      | cons a t ih =>
        have ha : key a ∈ xs := hM a List.mem_cons_self
        have ht : ∀ r ∈ t, key r ∈ xs := fun r hr => hM r (List.mem_cons_of_mem a hr)
        have hstep : ∀ (ys : List U),
            (ys.map fun x => (a :: t).filter (fun r => key r == x)).flatten.Perm
              ((ys.map fun x => if key a == x then [a] else []).flatten ++
                (ys.map fun x => t.filter (fun r => key r == x)).flatten) := by
          intro ys
          have hsplit : ∀ x : U,
              (a :: t).filter (fun r => key r == x) =
                (if key a == x then [a] else []) ++ t.filter (fun r => key r == x) := by
            intro x
            by_cases h : (key a == x) = true <;> simp [h]
          simp_rw [hsplit]
          induction ys with
          | nil => simp
          | cons y ys' ihY =>
            simp only [List.map_cons, List.flatten_cons, List.append_assoc]
            exact List.Perm.append_left _
              ((List.Perm.append_left _ ihY).trans
                (by
                  rw [← List.append_assoc, ← List.append_assoc]
                  exact List.Perm.append_right _ List.perm_append_comm))
        have hsingle : ∀ (ys : List U), ys.Nodup → key a ∈ ys →
            (ys.map fun x => if key a == x then [a] else []).flatten = [a] := by
          intro ys hndY hmemY
          induction ys with
          | nil => simp at hmemY
          | cons y ys' ihY =>
            rw [List.nodup_cons] at hndY
            simp only [List.map_cons, List.flatten_cons]
            by_cases hky : key a = y
            · subst hky
              have hrest : (ys'.map fun x => if key a == x then [a] else []).flatten = [] := by
                rw [List.flatten_eq_nil_iff]
                intro l hl
                rcases List.mem_map.mp hl with ⟨x, hx, rfl⟩
                have hne : key a ≠ x := fun h => hndY.1 (h ▸ hx)
                simp [hne]
              rw [hrest, beq_self_eq_true, ite_eq_left rfl, List.append_nil]
            · have hmem' : key a ∈ ys' := by
                rcases List.mem_cons.mp hmemY with rfl | h'
                · exact (hky rfl).elim
                · exact h'
              have hf : (key a == y) = false := beq_false_of_ne hky
              rw [hf, ite_eq_right (by decide), List.nil_append]
              exact ihY hndY.2 hmem'
        exact ((hstep xs).trans (by rw [hsingle xs hxs ha]; exact List.Perm.cons a (ih ht)))
    exact hgen heavyKeysList H hnd fun r hr => hcov r (List.mem_filter.mp hr).1
      (List.mem_filter.mp hr).2
  have hL_perm : ((List.finRange B).map fun b =>
      let C_b := A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b))
      if hm : 0 < C_b.length then
        (parRadixSort C_b.length K hm (fun r => g b hm (key r)) C_b).val
      else []).flatten.Perm L := by
    have hbase : ((List.finRange B).map fun b =>
        L.filter (fun r => bucket (key r) == b)).flatten.Perm L := by
      rw [← parCountingSort_val (fun r => bucket (key r)) L]
      exact parCountingSort_perm (fun r => bucket (key r)) L
    refine List.Perm.trans ?_ hbase
    have heach : ∀ b : Fin B,
        (let C_b := A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b))
          if hm : 0 < C_b.length then
            (parRadixSort C_b.length K hm (fun r => g b hm (key r)) C_b).val
          else []).Perm (L.filter (fun r => bucket (key r) == b)) := by
      intro b
      have hC_eq : A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b)) =
          L.filter (fun r => bucket (key r) == b) := by
        simp [L, List.filter_filter, Bool.and_comm]
      dsimp only
      split_ifs with hm
      · exact (parRadixSort_perm _ K hm _ _).trans (by rw [hC_eq])
      · have hnil : A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b)) = [] :=
          List.eq_nil_of_length_eq_zero (by omega)
        rw [← hC_eq, hnil]
    have hmap_perm : ∀ (bs : List (Fin B)),
        (bs.map fun b =>
          let C_b := A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b))
          if hm : 0 < C_b.length then
            (parRadixSort C_b.length K hm (fun r => g b hm (key r)) C_b).val
          else []).flatten.Perm
        (bs.map fun b => L.filter (fun r => bucket (key r) == b)).flatten := by
      intro bs
      induction bs with
      | nil => simp
      | cons b bs' ih =>
        simp only [List.map_cons, List.flatten_cons]
        exact (heach b).append ih
    exact hmap_perm (List.finRange B)
  exact (hH_perm.append hL_perm).trans hpart

/-- `assembleSemisortOutput` produces a valid semisort whenever `heavyKeysList` is duplicate-free
and every per-bucket hash `g b` is collision-free on its bucket's distinct keys. -/
theorem assembleSemisortOutput_isSemisorted {Record U : Type*} [DecidableEq U]
    (key : Record → U) (A : List Record) (isHeavy : U → Bool)
    {heavyKeysList : List U} (hnd : heavyKeysList.Nodup)
    {B : ℕ} (bucket : U → Fin B) (K : ℕ)
    (g : ∀ b : Fin B,
      0 < (A.filter fun r => !isHeavy (key r) && (bucket (key r) == b)).length →
      U → Fin (((A.filter fun r => !isHeavy (key r) && (bucket (key r) == b)).length) ^ K))
    (hinj : ∀ (b : Fin B)
      (hm : 0 < (A.filter fun r => !isHeavy (key r) && (bucket (key r) == b)).length),
      Set.InjOn (g b hm) {u | ∃ r ∈ A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b)),
        key r = u}) :
    IsSemisorted key (assembleSemisortOutput key A isHeavy heavyKeysList bucket K g) := by
  unfold assembleSemisortOutput
  dsimp only
  refine isSemisorted_append key ?_ ?_ ?_
  · refine isSemisorted_flatten_of_disjoint key ?_ ?_
    · intro s hs
      rcases List.mem_map.mp hs with ⟨x, _, rfl⟩
      intro i j k hi hj hk _ _ _
      have hki : key ((A.filter (fun r => isHeavy (key r) && (key r == x)))[i]'hi) = x := by
        simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (List.getElem_mem hi)).2).2
      have hkj : key ((A.filter (fun r => isHeavy (key r) && (key r == x)))[j]'hj) = x := by
        simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (List.getElem_mem hj)).2).2
      rw [hki, hkj]
    · rw [List.pairwise_map]
      refine hnd.imp_of_mem fun {x y} _ _ hxy => ?_
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : key r₁ = x := by
        simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hr₁).2).2
      have h2 : key r₂ = y := by
        simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hr₂).2).2
      exact hxy (h1.symm.trans (heq.trans h2))
  · refine isSemisorted_flatten_of_disjoint key ?_ ?_
    · intro s hs
      rcases List.mem_map.mp hs with ⟨b, _, rfl⟩
      split_ifs with hm
      · exact (localSemisort_bucket_correct key K _ hm (g b hm) (hinj b hm)).2.1
      · intro hi; simp at hi
    · rw [List.pairwise_map]
      refine (List.nodup_finRange B).imp_of_mem fun {b₁ b₂} _ _ hne => ?_
      intro r₁ hr₁ r₂ hr₂ heq
      have hmem1 : r₁ ∈ A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b₁)) := by
        split_ifs at hr₁ with hm1
        · exact (parRadixSort_perm _ K hm1 _ _).mem_iff.mp hr₁
        · simp at hr₁
      have hmem2 : r₂ ∈ A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b₂)) := by
        split_ifs at hr₂ with hm2
        · exact (parRadixSort_perm _ K hm2 _ _).mem_iff.mp hr₂
        · simp at hr₂
      have hb1 : bucket (key r₁) = b₁ := by
        simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hmem1).2).2
      have hb2 : bucket (key r₂) = b₂ := by
        simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hmem2).2).2
      exact hne (hb1.symm.trans ((congrArg bucket heq).trans hb2))
  · intro r₁ hr₁ r₂ hr₂ heq
    rcases List.mem_flatten.mp hr₁ with ⟨s₁, hs₁, hr₁s⟩
    rcases List.mem_map.mp hs₁ with ⟨x, _, rfl⟩
    have hh1 : isHeavy (key r₁) = true := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hr₁s).2).1
    rcases List.mem_flatten.mp hr₂ with ⟨s₂, hs₂, hr₂s⟩
    rcases List.mem_map.mp hs₂ with ⟨b, _, rfl⟩
    have hmem2 : r₂ ∈ A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b)) := by
      split_ifs at hr₂s with hm2
      · exact (parRadixSort_perm _ K hm2 _ _).mem_iff.mp hr₂s
      · simp at hr₂s
    have hh2 : isHeavy (key r₂) = false := by
      simpa using (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hmem2).2).1
    rw [heq, hh2] at hh1
    exact Bool.false_ne_true hh1

/-! ### Full Algorithm 1 (`parallelSemisortAlg`) & Theorem 3.1 (`thm:main`) -/

/-- Full Algorithm 1 (`main.tex:579-632`) modeled as a `RandParAlg (List Record)`:
samples `ω ~ samplePMF n p_s` and simple tabulation seed `T_tab`, runs heavy and light placement
(`placementProcess` when the respective sub-array has size `≥ n / log n`), runs independent
geometric rehash loops (`shiftedGeometricPMF`) with 2-universal hashing and `parRadixSort` on the
light buckets, and falls back to comparison sort (`parMergeSort`) if a placement restart or
under-allocation occurs so every output in the support is guaranteed semisorted. -/
noncomputable def parallelSemisortAlg {Record α : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder α] {c_tab : ℕ} (key : Record → Fin c_tab → α) (A : List Record)
    (K : ℕ) (hK : 3 ≤ K) (α_slack c_under τ : ℝ) (hα : 2 ≤ α_slack)
    (d T_rounds : ℕ) : RandParAlg (List Record) := by
  classical
  exact (
  let n := A.length
  let p_s := semisortSampleProb n
  let w := semisortBucketBits n
  let B := 2 ^ w
  let keyFn : Fin n → Fin c_tab → α := fun i => key (A[i.val]'i.isLt)
  let fallback : ParResult (List Record) :=
    parMergeSort (fun r₁ r₂ => decide (toLex (key r₁) ≤ toLex (key r₂))) A
  (sampleTabPMF n c_tab α w p_s).bind fun ⟨ω, T_tab⟩ =>
    let bucket : (Fin c_tab → α) → Fin B := simpleTabHash T_tab
    let isHeavy : (Fin c_tab → α) → Bool := fun x => decide (τ ≤ (keySampleCount keyFn x ω : ℝ))
    let H_list := A.filter (fun r => isHeavy (key r))
    let L_list := A.filter (fun r => !isHeavy (key r))
    let S_size := sampleCount Finset.univ ω
    let cost_p1 : WorkDepth :=
      WorkDepth.seq ⟨n + 1, logDepth n⟩
        (WorkDepth.seq ⟨2 * S_size * logDepth S_size + 1, 2 * logDepth S_size⟩
          ⟨4 * n + 1, 4 * logDepth n⟩)
    if h_u : ω ∈ underAllocEvent keyFn bucket p_s c_under then
      PMF.pure ⟨fallback.val, WorkDepth.seq cost_p1 fallback.cost⟩
    else
      let instH := heavyPlacementInstance (τ := τ) keyFn bucket hα h_u
      let instL := lightPlacementInstance (τ := τ) keyFn bucket hα h_u
      (placementProcess instH d T_rounds).bind fun trH =>
        (placementProcess instL d T_rounds).bind fun trL =>
          let failH := decide (∃ j, placementFinalState trH j = none)
          let failL := decide (∃ j, placementFinalState trL j = none)
          let heavySmall := decide ((H_list.length : ℝ) < (n : ℝ) / Real.log (n : ℝ))
          let lightSmall := decide ((L_list.length : ℝ) < (n : ℝ) / Real.log (n : ℝ))
          if (!heavySmall && failH) || (!lightSmall && failL) then
            PMF.pure ⟨fallback.val, WorkDepth.seq cost_p1 fallback.cost⟩
          else
            let C_bucket : Fin B → List Record := fun b =>
              A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b))
            let p_bucket : Fin B → I := fun b =>
              if hm : 1 ≤ (C_bucket b).length then
                (exists_collisionFree_twoUniversal key (C_bucket b) hm hK).choose_spec.choose
              else 1
            let g_bucket : ∀ b : Fin B, 0 < (C_bucket b).length →
                (Fin c_tab → α) → Fin ((C_bucket b).length ^ K) := fun b hm =>
              (exists_collisionFree_twoUniversal key (C_bucket b) hm hK).choose
            let heavyKeysList : List (Fin c_tab → α) :=
              (A.filter (fun r => isHeavy (key r)) |>.map key).dedup
            let out : List Record :=
              assembleSemisortOutput key A isHeavy heavyKeysList bucket K g_bucket
            let cost_H : WorkDepth :=
              if heavySmall then
                ⟨2 * H_list.length * logDepth H_list.length + 1, 2 * logDepth H_list.length⟩
              else
                ⟨T_rounds * numBlocks (heavyIndices keyFn τ ω).card d + 1,
                  T_rounds * logDepth n + 1⟩
            let T_space : ℕ :=
              Nat.ceil (totalAllocatedSpace keyFn bucket p_s c_under α_slack τ ω)
            let cost_pack : WorkDepth := ⟨4 * (T_space + n) + 1, 4 * logDepth (T_space + n)⟩
            (RandParAlg.piFin (fun b : Fin B => shiftedGeometricPMF (p_bucket b))).map fun X =>
              let cost_L : WorkDepth :=
                if lightSmall then
                  ⟨2 * L_list.length * logDepth L_list.length + 1, 2 * logDepth L_list.length⟩
                else
                  let plCost : WorkDepth :=
                    ⟨T_rounds * numBlocks (lightIndices keyFn τ ω).card d + 1,
                      T_rounds * logDepth n + 1⟩
                  let locCost : WorkDepth :=
                    WorkDepth.par (fun b : Fin B =>
                      if (C_bucket b).length = 0 then WorkDepth.zero
                      else ⟨X b * (K * (8 * (C_bucket b).length + 1)),
                        X b * (K * (2 * (C_bucket b).length + 1))⟩)
                  WorkDepth.seq plCost locCost
              ⟨out, WorkDepth.seq cost_p1
                (WorkDepth.seq cost_H (WorkDepth.seq cost_L cost_pack))⟩
  )

/-- Every outcome in the support of `parallelSemisortAlg` is a valid semisorted permutation of `A`
(`main.tex:523-524`). -/
theorem parallelSemisortAlg_correct {Record α : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder α] {c_tab : ℕ} (key : Record → Fin c_tab → α) (A : List Record)
    (K : ℕ) (hK : 3 ≤ K) (α_slack c_under τ : ℝ) (hα : 2 ≤ α_slack)
    (d T_rounds : ℕ) {r : ParResult (List Record)}
    (hr : r ∈ (parallelSemisortAlg key A K hK α_slack c_under τ hα d T_rounds).support) :
    r.val.Perm A ∧ IsSemisorted key r.val := by
  classical
  have hfb : (parMergeSort (fun r₁ r₂ : Record => decide (toLex (key r₁) ≤
    toLex (key r₂))) A).val.Perm A ∧
      IsSemisorted key
        (parMergeSort (fun r₁ r₂ : Record => decide (toLex (key r₁) ≤ toLex (key r₂))) A).val := by
    refine ⟨parMergeSort_perm _ A, ?_⟩
    have hpw := parMergeSort_pairwise
      (fun r₁ r₂ : Record => decide (toLex (key r₁) ≤ toLex (key r₂)))
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by
        rcases le_total (toLex (key a)) (toLex (key b)) with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h)) A
    have hss_lex : IsSemisorted (fun r => toLex (key r))
        (parMergeSort (fun r₁ r₂ : Record => decide (toLex (key r₁) ≤ toLex (key r₂))) A).val :=
      isSemisorted_of_pairwise_le (fun r => toLex (key r)) (hpw.imp fun h => of_decide_eq_true h)
    intro i j k hi hj hk hij hjk hik
    exact toLex.injective (hss_lex hi hj hk hij hjk (congrArg toLex hik))
  unfold parallelSemisortAlg at hr
  dsimp only at hr
  simp only [PMF.mem_support_bind_iff] at hr
  rcases hr with ⟨⟨ω, T_tab⟩, _, hr⟩
  dsimp only at hr
  by_cases h_u : ω ∈ underAllocEvent (fun i : Fin A.length => key (A[i.val]'i.isLt))
      (simpleTabHash T_tab) (semisortSampleProb A.length) c_under
  · rw [dite_eq_left h_u] at hr
    simp only [PMF.mem_support_pure_iff] at hr
    subst hr
    exact hfb
  · rw [dite_eq_right h_u] at hr
    simp only [PMF.mem_support_bind_iff] at hr
    rcases hr with ⟨trH, _, trL, _, hr⟩
    by_cases hfail : ((!decide (((A.filter fun r =>
          decide (τ ≤ (keySampleCount (fun i : Fin A.length => key (A[i.val]'i.isLt))
            (key r) ω : ℝ))).length : ℝ) < (A.length : ℝ) / Real.log (A.length : ℝ)) &&
        decide (∃ j, placementFinalState trH j = none)) ||
        (!decide (((A.filter fun r =>
          !decide (τ ≤ (keySampleCount (fun i : Fin A.length => key (A[i.val]'i.isLt))
            (key r) ω : ℝ))).length : ℝ) < (A.length : ℝ) / Real.log (A.length : ℝ)) &&
        decide (∃ j, placementFinalState trL j = none))) = true
    · rw [ite_eq_left hfail] at hr
      simp only [PMF.mem_support_pure_iff] at hr
      subst hr
      exact hfb
    · rw [ite_eq_right hfail] at hr
      simp only [PMF.mem_support_map_iff] at hr
      rcases hr with ⟨X, _, rfl⟩
      dsimp only
      let keyFn : Fin A.length → Fin c_tab → α := fun i => key (A[i.val]'i.isLt)
      let bucket := simpleTabHash T_tab
      let isHeavy : (Fin c_tab → α) → Bool := fun x => decide (τ ≤ (keySampleCount keyFn x ω : ℝ))
      let heavyKeysList := (A.filter (fun r => isHeavy (key r)) |>.map key).dedup
      have hnd : heavyKeysList.Nodup := List.nodup_dedup _
      have hcov : ∀ r ∈ A, isHeavy (key r) = true → key r ∈ heavyKeysList := by
        intro r hrA hh
        rw [List.mem_dedup, List.mem_map]
        exact ⟨r, List.mem_filter.mpr ⟨hrA, hh⟩, rfl⟩
      have hinj : ∀ (b : Fin (2 ^ semisortBucketBits A.length))
          (hm : 0 < (A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b))).length),
          Set.InjOn
            (exists_collisionFree_twoUniversal key
              (A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b))) hm hK).choose
            {u | ∃ r ∈ A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b)), key r =
              u} := fun b hm =>
        (exists_collisionFree_twoUniversal key _ hm hK).choose_spec.choose_spec.1
      exact ⟨assembleSemisortOutput_perm key A isHeavy hnd hcov bucket K _,
        assembleSemisortOutput_isSemisorted key A isHeavy hnd bucket K _ hinj⟩

private theorem filter_list_length_eq_card {Record : Type*} (A : List Record) (P : Record → Bool) :
    (A.filter P).length = (Finset.univ.filter fun i : Fin A.length => P (A[i.val]'i.isLt) =
      true).card := by
  induction A with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    have hsplit : (Finset.univ.filter fun i : Fin (t.length + 1) =>
          P ((a :: t)[i.val]'i.isLt) = true).card =
        (if P a = true then 1 else 0) +
        (Finset.univ.filter fun i : Fin t.length => P (t[i.val]'i.isLt) = true).card := by
      have hsum : ∀ {m : ℕ} (Q : Fin m → Prop) [DecidablePred Q],
          (Finset.univ.filter Q).card = ∑ i : Fin m, if Q i then 1 else 0 := by
        intro m Q _
        rw [Finset.sum_boole, Nat.cast_id]
      rw [hsum, Fin.sum_univ_succ, hsum]
      rfl
    rw [hsplit]
    by_cases hPa : P a = true <;> simp [hPa, ih, Nat.add_comm]

/-- Upper bound `(logDepth n : ℝ) ≤ 4 * Real.log n` for `n ≥ 3`. -/
theorem logDepth_le_real {n : ℕ} (hn : 3 ≤ n) :
    (logDepth n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1)
          (lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith))
  have hclog_le : (Nat.clog 2 (n + 1) : ℝ) ≤ 2 * Real.log (n : ℝ) + 1 := by
    have hlt : 2 ^ (Nat.clog 2 (n + 1) - 1) < n + 1 :=
      Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n + 1)
    have hpos : 1 ≤ Nat.clog 2 (n + 1) := Nat.clog_pos (by norm_num) (by omega : 1 < n + 1)
    have h2 : (2 : ℝ) ^ (Nat.clog 2 (n + 1) - 1) ≤ (n : ℝ) := by
      have : 2 ^ (Nat.clog 2 (n + 1) - 1) ≤ n := by omega
      exact_mod_cast this
    have hlog2 : ((Nat.clog 2 (n + 1) - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (by positivity) h2
      rwa [Real.log_pow] at h
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have : (2 : ℝ) ≥ Real.exp (1 / 2) := by
        have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hlt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h := Real.log_le_log (Real.exp_pos _) this
      rwa [Real.log_exp] at h
    have hsub : ((Nat.clog 2 (n + 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (n + 1) : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [hsub] at hlog2
    have hnn : 0 ≤ (Nat.clog 2 (n + 1) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (Nat.clog 2 (n + 1) : ℝ) := by exact_mod_cast hpos
      linarith
    nlinarith
  rw [logDepth_eq]
  push_cast
  linarith

/-- Multiplicative growth bound `logDepth m ≤ logDepth n + ⌈log₂ k⌉` when `m ≤ k * n`. -/
theorem logDepth_mul_le {m n k : ℕ} (hk : 1 ≤ k) (hm : m ≤ k * n) :
    logDepth m ≤ logDepth n + Nat.clog 2 k := by
  rw [logDepth_eq, logDepth_eq]
  have hpow : m + 1 ≤ 2 ^ (Nat.clog 2 (n + 1) + Nat.clog 2 k) := by
    rw [pow_add]
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by norm_num) (n + 1)
    have h2 : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
    have hmul : (n + 1) * k ≤ 2 ^ Nat.clog 2 (n + 1) * 2 ^ Nat.clog 2 k :=
      Nat.mul_le_mul h1 h2
    have hstep : m + 1 ≤ (n + 1) * k := by nlinarith
    exact hstep.trans hmul
  have hclog : Nat.clog 2 (m + 1) ≤ Nat.clog 2 (n + 1) + Nat.clog 2 k :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hpow
  omega

private theorem log_sq_le_linear_eventually {C : ℝ} (hC : 0 < C) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → (Real.log (n : ℝ)) ^ 2 ≤ C * (n : ℝ) ^ (1 : ℝ) := by
  let A : ℝ := 16 / C
  let N₀ : ℕ := max 2 (Nat.ceil (A ^ 2) + 1)
  refine ⟨N₀, le_max_left _ _, fun n hn => ?_⟩
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hsq : (Real.log (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc (Real.log (n : ℝ)) ^ 2
        ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = 16 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = 16 * (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
          norm_num
  have hA_le : A ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : A ^ 2 ≤ (n : ℝ) := by
      have : Nat.ceil (A ^ 2) ≤ n := le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn)
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    calc A = (A ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast A 2, ← Real.rpow_mul (by dsimp only [A]; positivity)]
          norm_num
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (sq_nonneg A) h1 (by norm_num)
  calc (Real.log (n : ℝ)) ^ 2
      ≤ 16 * (n : ℝ) ^ (1 / 2 : ℝ) := hsq
    _ = C * A * (n : ℝ) ^ (1 / 2 : ℝ) := by dsimp only [A]; field_simp
    _ ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le hC.le) (by positivity)
    _ = C * (n : ℝ) ^ (1 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num

private theorem semisort_outer_bad_le {n c_tab w : ℕ} {α : Type v} [Fintype α] [DecidableEq α]
    (keyFn : Fin n → Fin c_tab → α) (p_s : I) {γ C_4 : ℝ} (hγ : 0 < γ)
    (hn3 : 3 ≤ n) (hB_le_n : 2 ^ w ≤ n)
    (hp_eq : (p_s : ℝ) = 1 / Real.log (n : ℝ))
    (hlog_samp : (Real.log (n : ℝ)) ^ 2 ≤ 1 / (10 * (γ + 2)) * (n : ℝ))
    (hL4_app : ((sampleTabPMF n c_tab α w p_s).toOuterMeasure
      {p | ∃ b : Fin (2 ^ w), C_4 * (Real.log (n : ℝ)) ^ 4 <
        (lightBucketSize keyFn (4 * (γ + 4) * Real.log (n : ℝ)) p.1 p.2 b : ℝ)}).toReal ≤
      (n : ℝ) ^ (-(γ + 2))) :
    let c_under' : ℝ := γ + 3
    let τ : ℝ := 4 * (γ + 4) * Real.log (n : ℝ)
    let BadOuter : Set ((Fin n → Bool) × SimpleTabSeed c_tab α w) :=
      {p | p.1 ∈ underAllocEvent keyFn (simpleTabHash p.2) p_s c_under'} ∪
      {p | (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) ≤ (sampleCount Finset.univ p.1 : ℝ)} ∪
      {p | ∃ b : Fin (2 ^ w),
        C_4 * (Real.log (n : ℝ)) ^ 4 < (lightBucketSize keyFn τ p.1 p.2 b : ℝ)}
    ((sampleTabPMF n c_tab α w p_s).toOuterMeasure BadOuter).toReal ≤
      4 * (n : ℝ) ^ (-(γ + 2)) := by
  intro c_under' τ BadOuter
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp_pos : 0 < (p_s : ℝ) := by rw [hp_eq]; positivity
  have h1 : ((sampleTabPMF n c_tab α w p_s).toOuterMeasure
      {p | p.1 ∈ underAllocEvent keyFn (simpleTabHash p.2) p_s c_under'}).toReal ≤
      2 * (n : ℝ) ^ (-(γ + 2)) := by
    rw [sampleTabPMF_comm]
    have hbind := pmf_toReal_bind_le_of_bad (PMF.uniformOfFintype (SimpleTabSeed c_tab α w))
      (fun T_tab => (samplePMF n p_s).map fun ω => (ω, T_tab))
      {p | p.1 ∈ underAllocEvent keyFn (simpleTabHash p.2) p_s c_under'}
      ∅ (bound := 2 * (n : ℝ) ^ (-(γ + 2))) (by positivity) fun T_tab _ => by
      rw [PMF.toOuterMeasure_map_apply]
      have hpre : (fun ω => (ω, T_tab)) ⁻¹'
          {p | p.1 ∈ underAllocEvent keyFn (simpleTabHash p.2) p_s c_under'} =
          underAllocEvent keyFn (simpleTabHash T_tab) p_s c_under' := rfl
      rw [hpre]
      have hc_nn : 0 ≤ c_under' := by dsimp only [c_under']; linarith
      have hu := no_under_alloc_le_two_pow (by omega : 1 ≤ n) hB_le_n keyFn
        (simpleTabHash T_tab) hp_pos hc_nn
      have hexp : 1 - c_under' = -(γ + 2) := by dsimp only [c_under']; ring
      rwa [hexp] at hu
    simpa using hbind
  have h2 : ((sampleTabPMF n c_tab α w p_s).toOuterMeasure
      {p | (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) ≤ (sampleCount Finset.univ p.1 : ℝ)}).toReal ≤
      (n : ℝ) ^ (-(γ + 2)) := by
    have heq : (sampleTabPMF n c_tab α w p_s).toOuterMeasure
          {p | (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) ≤ (sampleCount Finset.univ p.1 : ℝ)} =
        (samplePMF n p_s).toOuterMeasure
          {ω | (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) ≤ (sampleCount Finset.univ ω : ℝ)} := by
      rw [← sampleTabPMF_map_fst n c_tab α w p_s, PMF.toOuterMeasure_map_apply]; rfl
    rw [heq]
    refine (sampleSize_tail n p_s).1.trans ?_
    rw [Real.rpow_def_of_pos hn_pos, hp_eq]
    refine Real.exp_le_exp.mpr ?_
    have hdiv : (n : ℝ) * (1 / Real.log (n : ℝ)) / 10 = (n : ℝ) / (10 * Real.log (n : ℝ)) := by ring
    rw [hdiv]
    have hineq : (γ + 2) * Real.log (n : ℝ) ≤ (n : ℝ) / (10 * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlog_samp (by positivity : 0 ≤ 10 * (γ + 2))
      have hc : 10 * (γ + 2) * (1 / (10 * (γ + 2)) * (n : ℝ)) = (n : ℝ) := by field_simp
      linarith
    linarith
  refine (pmf_toReal_union_le _ _ _).trans ?_
  have hu12 := pmf_toReal_union_le (sampleTabPMF n c_tab α w p_s)
    {p | p.1 ∈ underAllocEvent keyFn (simpleTabHash p.2) p_s c_under'}
    {p | (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) ≤ (sampleCount Finset.univ p.1 : ℝ)}
  linarith

private theorem semisort_T_space_le {n B : ℕ} {U : Type*} [DecidableEq U]
    (keyFn : Fin n → U) (bucket : U → Fin B) (p_s : I) {α_slack γ : ℝ}
    (hα : 2 ≤ α_slack) (hγ : 0 < γ) (hn3 : 3 ≤ n)
    (hp_eq : (p_s : ℝ) = 1 / Real.log (n : ℝ))
    (hB_hi_r : (B : ℝ) ≤ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2)
    (ω : Fin n → Bool)
      (hS_lt : (sampleCount Finset.univ ω : ℝ) < (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ))) :
    let c_under : ℝ := γ + 3
    let c_tau : ℝ := 4 * (γ + 4)
    let τ : ℝ := c_tau * Real.log (n : ℝ)
    let C_T : ℝ := α_slack * ((3 / 2) * (2 + 2 * c_under / c_tau +
      Real.sqrt (2 * c_under / c_tau)) + 2 * c_under * 2 / 1 + Real.sqrt (3 * c_under * 2 / 1))
    (Nat.ceil (totalAllocatedSpace keyFn bucket p_s c_under α_slack τ ω) : ℝ) ≤
      C_T * (n : ℝ) + 1 := by
  intro c_under c_tau τ C_T
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp_pos : 0 < (p_s : ℝ) := by rw [hp_eq]; positivity
  have hc_log_nn : 0 ≤ c_under * Real.log (n : ℝ) := by dsimp only [c_under]; positivity
  have hτ_pos : 0 < τ := by dsimp only [τ, c_tau]; positivity
  have hup := totalAllocatedSpace_le (α := α_slack) keyFn bucket hp_pos hc_log_nn
    (by linarith : 0 ≤ α_slack) hτ_pos ω
  set S : ℝ := (sampleCount Finset.univ ω : ℝ)
  have hS_le : S ≤ (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) := hS_lt.le
  have h2div_τ : 2 * (c_under * Real.log (n : ℝ)) / τ = 2 * c_under / c_tau := by
    dsimp only [τ, c_under, c_tau]; field_simp
  have hterm1 : (2 + 2 * (c_under * Real.log (n : ℝ)) / τ +
      Real.sqrt (2 * (c_under * Real.log (n : ℝ)) / τ)) * S / (p_s : ℝ) ≤
      ((3 / 2 : ℝ) * (2 + 2 * c_under / c_tau + Real.sqrt (2 * c_under / c_tau))) * (n : ℝ) := by
    rw [h2div_τ, div_le_iff₀ hp_pos]
    have hcoef_nn : 0 ≤ 2 + 2 * c_under / c_tau + Real.sqrt (2 * c_under / c_tau) := by
      dsimp only [c_under, c_tau]; positivity
    calc (2 + 2 * c_under / c_tau + Real.sqrt (2 * c_under / c_tau)) * S
        ≤ (2 + 2 * c_under / c_tau + Real.sqrt (2 * c_under / c_tau)) *
            ((3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ))) := mul_le_mul_of_nonneg_left hS_le hcoef_nn
      _ = _ := by ring
  have hterm2 : 2 * (c_under * Real.log (n : ℝ)) * (B : ℝ) / (p_s : ℝ) ≤
      (2 * c_under * 2 / 1) * (n : ℝ) := by
    rw [hp_eq]
    calc 2 * (c_under * Real.log (n : ℝ)) * (B : ℝ) / (1 / Real.log (n : ℝ))
        ≤ 2 * (c_under * Real.log (n : ℝ)) * (2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) /
            (1 / Real.log (n : ℝ)) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB_hi_r
            (by dsimp only [c_under]; positivity)) (by positivity)
      _ = (2 * c_under * 2 / 1) * (n : ℝ) := by dsimp only [c_under]; field_simp
  have hterm3 : Real.sqrt (2 * (c_under * Real.log (n : ℝ)) * (B : ℝ) * S) / (p_s : ℝ) ≤
      Real.sqrt (3 * c_under * 2 / 1) * (n : ℝ) := by
    have hrad : 2 * (c_under * Real.log (n : ℝ)) * (B : ℝ) * S ≤
        (3 * c_under * 2 / 1) * ((n : ℝ) * (p_s : ℝ)) ^ 2 := by
      have hBS : (B : ℝ) * S ≤
          (2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) * ((3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ))) :=
        mul_le_mul hB_hi_r hS_le (Nat.cast_nonneg _) (by positivity)
      calc 2 * (c_under * Real.log (n : ℝ)) * (B : ℝ) * S
          = 2 * (c_under * Real.log (n : ℝ)) * ((B : ℝ) * S) := by ring
        _ ≤ 2 * (c_under * Real.log (n : ℝ)) *
              ((2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) * ((3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)))) :=
            mul_le_mul_of_nonneg_left hBS (by dsimp only [c_under]; positivity)
        _ = (3 * c_under * 2 / 1) * ((n : ℝ) * (p_s : ℝ)) ^ 2 := by
            rw [hp_eq]; dsimp only [c_under]; field_simp
    rw [div_le_iff₀ hp_pos]
    calc Real.sqrt (2 * (c_under * Real.log (n : ℝ)) * (B : ℝ) * S)
        ≤ Real.sqrt ((3 * c_under * 2 / 1) * ((n : ℝ) * (p_s : ℝ)) ^ 2) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt (3 * c_under * 2 / 1) * ((n : ℝ) * (p_s : ℝ)) := by
          rw [Real.sqrt_mul (by dsimp only [c_under]; positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (3 * c_under * 2 / 1) * (n : ℝ) * (p_s : ℝ) := by ring
  have hTS_le : totalAllocatedSpace keyFn bucket p_s c_under α_slack τ ω ≤ C_T * (n : ℝ) := by
    calc totalAllocatedSpace keyFn bucket p_s c_under α_slack τ ω
        ≤ α_slack * ((2 + 2 * (c_under * Real.log (n : ℝ)) / τ +
            Real.sqrt (2 * (c_under * Real.log (n : ℝ)) / τ)) * S / (p_s : ℝ) +
            2 * (c_under * Real.log (n : ℝ)) * (B : ℝ) / (p_s : ℝ) +
            Real.sqrt (2 * (c_under * Real.log (n : ℝ)) * (B : ℝ) * S) / (p_s : ℝ)) := by
          have heq : (α_slack / (p_s : ℝ)) * ((2 + 2 * (c_under * Real.log (n : ℝ)) / τ +
              Real.sqrt (2 * (c_under * Real.log (n : ℝ)) / τ)) * S +
              2 * (c_under * Real.log (n : ℝ)) * (B : ℝ) +
              Real.sqrt (2 * (c_under * Real.log (n : ℝ)) * (B : ℝ) * S)) =
              α_slack * ((2 + 2 * (c_under * Real.log (n : ℝ)) / τ +
              Real.sqrt (2 * (c_under * Real.log (n : ℝ)) / τ)) * S / (p_s : ℝ) +
              2 * (c_under * Real.log (n : ℝ)) * (B : ℝ) / (p_s : ℝ) +
              Real.sqrt (2 * (c_under * Real.log (n : ℝ)) * (B : ℝ) * S) / (p_s : ℝ)) := by ring
          linarith
      _ ≤ α_slack * (((3 / 2 : ℝ) * (2 + 2 * c_under / c_tau +
            Real.sqrt (2 * c_under / c_tau))) * (n : ℝ) +
            (2 * c_under * 2 / 1) * (n : ℝ) + Real.sqrt (3 * c_under * 2 / 1) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = C_T * (n : ℝ) := by dsimp only [C_T]; ring
  have hceil := Nat.ceil_lt_add_one (totalAllocatedSpace_nonneg keyFn bucket hp_pos
    hc_log_nn (by linarith : 0 ≤ α_slack) ω (τ := τ))
  linarith

private theorem semisort_loc_work_le {B n K : ℕ} (m X : Fin B → ℕ)
    (hL_le_n : ∑ b : Fin B, m b ≤ n)
    (hW_lt : ∑ b : Fin B, (m b : ℝ) * (X b : ℝ) < 3 * ((∑ b : Fin B, m b : ℕ) : ℝ)) :
    ((∑ b : Fin B,
      (if m b = 0 then WorkDepth.zero
        else ⟨X b * (K * (8 * m b + 1)), X b * (K * (2 * m b + 1))⟩).work : ℕ) : ℝ) ≤
      27 * (K : ℝ) * (n : ℝ) := by
  have hterm : ∀ b : Fin B,
      ((if m b = 0 then WorkDepth.zero
        else ⟨X b * (K * (8 * m b + 1)), X b * (K * (2 * m b + 1))⟩).work : ℝ) ≤
      9 * (K : ℝ) * ((m b : ℝ) * (X b : ℝ)) := by
    intro b
    split_ifs with h0
    · simp [h0]
    · have hge1 : (1 : ℝ) ≤ (m b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
      push_cast
      have hXK : (0 : ℝ) ≤ (X b : ℝ) * (K : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith only [hge1, hXK]
  have hL_r : ((∑ b : Fin B, m b : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hL_le_n
  calc _ = ∑ b : Fin B, ((if m b = 0 then WorkDepth.zero
          else ⟨X b * (K * (8 * m b + 1)), X b * (K * (2 * m b + 1))⟩).work : ℝ) := by
          push_cast; rfl
    _ ≤ ∑ b : Fin B, 9 * (K : ℝ) * ((m b : ℝ) * (X b : ℝ)) := Finset.sum_le_sum fun b _ => hterm b
    _ = 9 * (K : ℝ) * ∑ b : Fin B, (m b : ℝ) * (X b : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ 9 * (K : ℝ) * (3 * ((∑ b : Fin B, m b : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hW_lt.le (by positivity)
    _ ≤ 27 * (K : ℝ) * (n : ℝ) := by
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
        nlinarith only [hL_r, hK_nn]

private theorem semisort_loc_depth_le {B K R : ℕ} (m X : Fin B → ℕ) {L_log C_4 c_R : ℝ}
    (hL_nn : 0 ≤ L_log) (hC4 : 0 < C_4) (hcR : 0 ≤ c_R)
    (hX_le : ∀ b : Fin B, X b ≤ R) (hR_le : (R : ℝ) ≤ c_R * L_log)
    (hm_le : ∀ b : Fin B, (m b : ℝ) ≤ C_4 * L_log ^ 4) :
    ((Finset.univ.sup (fun b : Fin B =>
      (if m b = 0 then WorkDepth.zero
        else ⟨X b * (K * (8 * m b + 1)), X b * (K * (2 * m b + 1))⟩).depth) : ℕ) : ℝ) ≤
      3 * (K : ℝ) * C_4 * c_R * L_log ^ 5 := by
  have hnat : Finset.univ.sup (fun b : Fin B =>
      (if m b = 0 then WorkDepth.zero
        else ⟨X b * (K * (8 * m b + 1)), X b * (K * (2 * m b + 1))⟩).depth) ≤
      Nat.floor (3 * (K : ℝ) * C_4 * c_R * L_log ^ 5) := by
    refine Finset.sup_le fun b _ => Nat.le_floor ?_
    split_ifs with h0
    · simp only [WorkDepth.zero_depth, Nat.cast_zero]; positivity
    · have hge1 : (1 : ℝ) ≤ (m b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
      have hX_r : (X b : ℝ) ≤ (R : ℝ) := by exact_mod_cast hX_le b
      have hcb_r := hm_le b
      have hterm1 : (2 * (m b : ℝ) + 1) ≤ 3 * C_4 * L_log ^ 4 := by linarith only [hge1, hcb_r]
      have hmul : (X b : ℝ) * ((K : ℝ) * (2 * (m b : ℝ) + 1)) ≤
          (c_R * L_log) * ((K : ℝ) * (3 * C_4 * L_log ^ 4)) := by
        refine mul_le_mul (hX_r.trans hR_le) (mul_le_mul_of_nonneg_left hterm1 (Nat.cast_nonneg K))
          (by positivity) (by positivity)
      push_cast
      have halg : (c_R * L_log) * ((K : ℝ) * (3 * C_4 * L_log ^ 4)) =
          3 * (K : ℝ) * C_4 * c_R * L_log ^ 5 := by ring
      linarith only [hmul, halg]
  exact (by exact_mod_cast hnat : (_ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))

private theorem semisort_p1_pack_bounds {n S_size T_space : ℕ} {C_T : ℝ}
    (hn8 : 8 ≤ n) (hS_le_n : S_size ≤ n)
    (hS_r : (S_size : ℝ) ≤ (3 / 2 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)))
    (hT_space_le : (T_space : ℝ) ≤ C_T * (n : ℝ) + 1)
    (hlog_ge1 : 1 ≤ Real.log (n : ℝ)) :
    ((n + 1 + (2 * S_size * logDepth S_size + 1 + (4 * n + 1)) : ℕ) : ℝ) ≤ 20 * (n : ℝ) ∧
    ((logDepth n + (2 * logDepth S_size + 4 * logDepth n) : ℕ) : ℝ) ≤ 28 * Real.log (n : ℝ) ∧
    ((4 * (T_space + n) + 1 : ℕ) : ℝ) ≤ (4 * C_T + 5) * (n : ℝ) ∧
    ((4 * logDepth (T_space + n) : ℕ) : ℝ) ≤
      16 * Real.log (n : ℝ) + 4 * (Nat.clog 2 (Nat.ceil C_T + 3) : ℝ) ∧
    (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 5 ∧
    Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 5 ∧
    (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 5 := by
  have hn_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_n_le : (logDepth n : ℝ) ≤ 4 * Real.log (n : ℝ) := logDepth_le_real (by omega)
  have hlog_S_le : (logDepth S_size : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have hm : logDepth S_size ≤ logDepth n := by
      rw [logDepth_eq, logDepth_eq]
      exact Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.add_le_add_right hS_le_n 1)) 1
    exact le_trans (by exact_mod_cast hm) hlog_n_le
  have hwork_p1 : ((n + 1 + (2 * S_size * logDepth S_size + 1 + (4 * n + 1)) : ℕ) : ℝ) ≤
      20 * (n : ℝ) := by
    have hprod : 2 * (S_size : ℝ) * (logDepth S_size : ℝ) ≤ 12 * (n : ℝ) := by
      calc 2 * (S_size : ℝ) * (logDepth S_size : ℝ)
          ≤ 2 * ((3 / 2 : ℝ) * ((n : ℝ) / Real.log (n : ℝ))) * (4 * Real.log (n : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hS_r zero_le_two) hlog_S_le
              (Nat.cast_nonneg _) (by positivity)
        _ = 12 * (n : ℝ) := by field_simp; ring
    push_cast; linarith
  have hdepth_p1 : ((logDepth n + (2 * logDepth S_size + 4 * logDepth n) : ℕ) : ℝ) ≤
      28 * Real.log (n : ℝ) := by push_cast; linarith
  have hpack_work : ((4 * (T_space + n) + 1 : ℕ) : ℝ) ≤ (4 * C_T + 5) * (n : ℝ) := by
    push_cast; linarith
  have hpack_depth : ((4 * logDepth (T_space + n) : ℕ) : ℝ) ≤
      16 * Real.log (n : ℝ) + 4 * (Nat.clog 2 (Nat.ceil C_T + 3) : ℝ) := by
    have hTSn : T_space + n ≤ (Nat.ceil C_T + 3) * n := by
      have hCT_le : C_T ≤ (Nat.ceil C_T : ℝ) := Nat.le_ceil C_T
      have hle_r : ((T_space + n : ℕ) : ℝ) ≤ (((Nat.ceil C_T + 3) * n : ℕ) : ℝ) := by
        push_cast; nlinarith only [hT_space_le, hCT_le, hn_r]
      exact_mod_cast hle_r
    have hld := logDepth_mul_le (by omega : 1 ≤ Nat.ceil C_T + 3) hTSn
    have hld_r : (logDepth (T_space + n) : ℝ) ≤
        (logDepth n : ℝ) + (Nat.clog 2 (Nat.ceil C_T + 3) : ℝ) := by exact_mod_cast hld
    push_cast; linarith
  have h1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog_ge1]
  have h2 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlog_ge1, h1]
  have h3 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 := by nlinarith only [hlog_ge1, h2]
  exact ⟨hwork_p1, hdepth_p1, hpack_work, hpack_depth,
    by nlinarith only [hlog_ge1, h3], by nlinarith only [hlog_ge1, h3],
    by nlinarith only [hlog_ge1, h2, h1]⟩

/-- **Theorem 3.1 (`thm:main`, `main.tex:522-525, 775-817`)**:
For every `c_tab ≥ 1`, `K ≥ 3`, `α_slack ≥ 2`, and target exponent `γ > 0`, there exist constants
`C_W, C_D > 0` and threshold `N₀ : ℕ` such that for all `n ≥ N₀`, every finite linearly ordered
alphabet `α`, and every input array `A : List Record` of length `n` with keys
`key : Record → Fin c_tab → α`, `parallelSemisortAlg` always produces a valid semisorted
permutation of `A` and achieves work `≤ C_W * n` and depth `≤ C_D * (log n)^5` with probability
at least `1 - n^(-γ)`. -/
theorem parallel_semisort_whp {c_tab K : ℕ} (hc_tab : 1 ≤ c_tab) (hK : 3 ≤ K)
    {α_slack γ : ℝ} (hα : 2 ≤ α_slack) (hγ : 0 < γ) :
    ∃ (C_W C_D : ℝ) (N₀ : ℕ), 0 < C_W ∧ 0 < C_D ∧ 8 ≤ N₀ ∧
      ∀ {Record : Type u} {α : Type v} [Fintype α] [DecidableEq α] [LinearOrder α]
        (key : Record → Fin c_tab → α) (A : List Record),
        N₀ ≤ A.length →
        let n := A.length
        let c_under : ℝ := γ + 3
        let τ : ℝ := 4 * (γ + 4) * Real.log (n : ℝ)
        let d : ℕ := max 1 (Nat.ceil ((γ + 3) * Real.log (n : ℝ)))
        let T_rounds : ℕ := 16 * d
        let alg := parallelSemisortAlg key A K hK α_slack c_under τ hα d T_rounds
        (∀ r ∈ alg.support, r.val.Perm A ∧ IsSemisorted key r.val) ∧
        (alg.toOuterMeasure
          {r | ¬((r.cost.work : ℝ) ≤ C_W * (n : ℝ) ∧
                 (r.cost.depth : ℝ) ≤ C_D * (Real.log (n : ℝ)) ^ 5)}).toReal ≤
          (n : ℝ) ^ (-γ) := by
  let c_under : ℝ := γ + 3
  let c_tau : ℝ := 4 * (γ + 4)
  -- Lemma 3.4 threshold & bucket-size constant `C_4` (target failure `n^(-(γ + 2))`)
  obtain ⟨C_4, N_l4, hC4_pos, hNl4_ge3, hL4⟩ := light_bucket_size_whp.{v} hc_tab
    (γ := γ + 2) (c_p := 1) (C_B1 := 1 / 2) (by linarith) zero_lt_one (by norm_num)
  -- Lemma 3.5 super-polynomial threshold for `d = γ + 2`
  obtain ⟨N_l5, hNl5_ge2, hL5⟩ := light_internal_work_superpoly hC4_pos (d := γ + 2) (by linarith)
  -- Threshold `N_quad` so `2 * (log n)^2 ≤ n`
  obtain ⟨N_quad, _, hNquad⟩ := log_sq_le_linear_eventually (C := 1 / 2) (by norm_num)
  -- Threshold `N_samp` so `exp(-n / (10 * log n)) ≤ n^(-(γ + 2))` i.e. `10 (γ + 2) (log n)^2 ≤ n`
  obtain ⟨N_samp, _, hNsamp⟩ := log_sq_le_linear_eventually (C :=
    1 / (10 * (γ + 2))) (by positivity)
  -- Threshold `N_pl` so `d ≤ n / log n` (giving `d ≤ |H|, |L|` whenever `|H|, |L| ≥ n / log n`)
  obtain ⟨N_pl, _, hNpl⟩ := log_sq_le_linear_eventually (C := 1 / (γ + 5)) (by positivity)
  let N₀ : ℕ := max 8 (max N_l4 (max N_l5 (max N_quad (max N_samp N_pl))))
  -- Explicit space constant `C_T` from Lemma 3.3 with `c_p = 1, C_B = 2, c_τ = 4 (γ + 4)`
  let C_T : ℝ := α_slack * ((3 / 2) * (2 + 2 * c_under / c_tau + Real.sqrt (2 * c_under / c_tau)) +
    2 * c_under * 2 / 1 + Real.sqrt (3 * c_under * 2 / 1))
  have hCT_nn : 0 ≤ C_T := by dsimp only [C_T, c_under, c_tau]; positivity
  -- Explicit work & depth constants `C_W, C_D`
  let C_W : ℝ := 100 + 27 * (K : ℝ) + 4 * C_T
  let C_D : ℝ := 1000 + 200 * (γ + 4) + 4 * (Nat.clog 2 (Nat.ceil C_T + 3) : ℝ) +
    12 * (K : ℝ) * C_4 * (2 * (γ + 3) + 2)
  have hCW_pos : 0 < C_W := by dsimp only [C_W]; positivity
  have hCD_pos : 0 < C_D := by dsimp only [C_D]; positivity
  refine ⟨C_W, C_D, N₀, hCW_pos, hCD_pos, le_max_left _ _, ?_⟩
  intro Record α _ _ _ key A hA_len n c_under' τ d T_rounds alg
  refine ⟨fun r hr => parallelSemisortAlg_correct key A K hK α_slack c_under' τ hα d T_rounds hr,
    ?_⟩
  have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hA_len
  have hn3 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge8_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h := Real.log_le_log (Real.exp_pos _) this
    rwa [Real.log_exp] at h
  have hlog_ge32 : (3 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      have : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hle : Real.log (8 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge8_r
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith
  -- Bucket bounds `B = 2^w ∈ [(1/2) n / log^2 n, 2 n / log^2 n]` and `B ≤ n`
  have hquad : 2 * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
    have hNq : N_quad ≤ n := le_trans
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hA_len
    have h := hNquad n hNq
    rw [Real.rpow_one] at h; linarith
  set w := semisortBucketBits n
  set B := 2 ^ w
  have hB_pos_nat : 0 < B := pow_pos (by norm_num) w
  obtain ⟨hB_lo, hB_hi_r, hB_le_n⟩ := semisortBucketBits_bounds hn8 hquad
  -- Set up key function & parameters
  let p_s := semisortSampleProb n
  have hp_eq : (p_s : ℝ) = 1 / Real.log (n : ℝ) := semisortSampleProb_coe hn3
  have hp_pos : 0 < (p_s : ℝ) := by rw [hp_eq]; positivity
  let keyFn : Fin n → Fin c_tab → α := fun i => key (A[i.val]'i.isLt)
  -- Define the outer bad event `BadOuter` on `(ω, T_tab)`
  let BadOuter : Set ((Fin n → Bool) × SimpleTabSeed c_tab α w) :=
    {p | p.1 ∈ underAllocEvent keyFn (simpleTabHash p.2) p_s c_under'} ∪
    {p | (3 / 2 : ℝ) * ((n : ℝ) * (p_s : ℝ)) ≤ (sampleCount Finset.univ p.1 : ℝ)} ∪
    {p | ∃ b : Fin B, C_4 * (Real.log (n : ℝ)) ^ 4 < (lightBucketSize keyFn τ p.1 p.2 b : ℝ)}
  -- Bound `Pr[BadOuter] ≤ 4 * n^(-(γ + 2))`
  have hBadOuter_le : ((sampleTabPMF n c_tab α w p_s).toOuterMeasure BadOuter).toReal ≤
      4 * (n : ℝ) ^ (-(γ + 2)) := by
    have hNs : N_samp ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hA_len
    have hlog2 := hNsamp n hNs
    rw [Real.rpow_one] at hlog2
    have hNl4 : N_l4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA_len
    have hL4_app : ((sampleTabPMF n c_tab α w p_s).toOuterMeasure
        {p | ∃ b : Fin (2 ^ w), C_4 * (Real.log (n : ℝ)) ^ 4 <
          (lightBucketSize keyFn (4 * (γ + 4) * Real.log (n : ℝ)) p.1 p.2 b : ℝ)}).toReal ≤
        (n : ℝ) ^ (-(γ + 2)) := by
      have hτ_eq : 4 * (γ + 4) * Real.log (n : ℝ) = 4 * (γ + 2 + 2) * Real.log (n : ℝ) := by ring
      rw [hτ_eq]
      exact hL4 keyFn p_s hNl4 hp_eq hB_lo hB_le_n
    exact semisort_outer_bad_le keyFn p_s hγ hn3 hB_le_n hp_eq hlog2 hL4_app
  -- Now condition `parallelSemisortAlg` on `(ω, T_tab) ∉ BadOuter`
  let BadRes : Set (ParResult (List Record)) :=
    {r | ¬((r.cost.work : ℝ) ≤ C_W * (n : ℝ) ∧ (r.cost.depth : ℝ) ≤ C_D * (Real.log (n : ℝ)) ^ 5)}
  have hmain : (alg.toOuterMeasure BadRes).toReal ≤
      ((sampleTabPMF n c_tab α w p_s).toOuterMeasure BadOuter).toReal +
        4 * (n : ℝ) ^ (-(γ + 2)) := by
    refine pmf_toReal_bind_le_of_bad (sampleTabPMF n c_tab α w p_s) _ BadRes BadOuter
      (bound := 4 * (n : ℝ) ^ (-(γ + 2))) (by positivity) ?_
    rintro ⟨ω, T_tab⟩ hgood
    classical
    simp only [BadOuter, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists,
      not_lt] at hgood
    rcases hgood with ⟨⟨hnot_u, hS_lt⟩, hbuck_le⟩
    dsimp only
    rw [dite_eq_right hnot_u]
    let bucket := simpleTabHash T_tab
    let isHeavy : (Fin c_tab → α) → Bool := fun x => decide (τ ≤ (keySampleCount keyFn x ω : ℝ))
    let H_list := A.filter (fun r => isHeavy (key r))
    let L_list := A.filter (fun r => !isHeavy (key r))
    let instH := heavyPlacementInstance (τ := τ) keyFn bucket hα hnot_u
    let instL := lightPlacementInstance (τ := τ) keyFn bucket hα hnot_u
    -- Placement failure probabilities via Corollary 2.1 (`placement_all_blocks_whp`)
    have hH_card_le : (heavyIndices keyFn τ ω).card ≤ n := card_heavyIndices_le keyFn τ ω
    have hL_card_le : (lightIndices keyFn τ ω).card ≤ n := card_lightIndices_le keyFn τ ω
    have hplH := placement_all_blocks_whp hn2 hH_card_le instH (γ + 2)
    have hplL := placement_all_blocks_whp hn2 hL_card_le instL (γ + 2)
    -- `d ≤ n / log n` (so `d ≤ |H|` when `¬heavySmall`, and `d ≤ |L|` when `¬lightSmall`)
    have hd_r : (d : ℝ) ≤ (γ + 4) * Real.log (n : ℝ) := by
      have hceil : (Nat.ceil ((γ + 3) * Real.log (n : ℝ)) : ℝ) ≤
          (γ + 3) * Real.log (n : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h1 : (1 : ℝ) ≤ (γ + 4) * Real.log (n : ℝ) := by nlinarith
      dsimp only [d]; push_cast
      exact max_le h1 (by linarith)
    have hd_le_nlog : (d : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
      have hNpl' : N_pl ≤ n := le_trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))) hA_len
      have hlog2 := hNpl n hNpl'
      rw [Real.rpow_one] at hlog2
      rw [le_div_iff₀ hlog_pos]
      have h1 : (γ + 5) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ γ + 5)
        have hc : (γ + 5) * (1 / (γ + 5) * (n : ℝ)) = (n : ℝ) := by field_simp
        linarith
      nlinarith
    -- Match list lengths to `Finset` cardinalities
    have hH_len_eq : H_list.length = (heavyIndices keyFn τ ω).card := by
      dsimp only [H_list, isHeavy]
      rw [heavyIndices_eq_filter, filter_list_length_eq_card]
      congr 1
    have hL_len_eq : L_list.length = (lightIndices keyFn τ ω).card := by
      dsimp only [L_list, isHeavy]
      rw [lightIndices_eq_filter, filter_list_length_eq_card]
      congr 1; ext i; simp [keyFn, not_le]
    -- Space upper bound `T_space ≤ C_T * n + 1` (from Lemma 3.3 deterministic bound!)
    have hT_space_le : (Nat.ceil (totalAllocatedSpace keyFn bucket p_s c_under' α_slack τ ω) : ℝ) ≤
        C_T * (n : ℝ) + 1 :=
      semisort_T_space_le keyFn bucket p_s hα hγ hn3 hp_eq hB_hi_r ω hS_lt
    have hd_eq_pl : max 1 (Nat.ceil (((γ + 2) + 1) * Real.log (n : ℝ))) = d := by
      dsimp only [d]; congr 2; ring
    have hsubst : ∀ {k m : ℕ} (inst : PlacementInstance k m) {d₁ d₂ : ℕ}, d₁ = d₂ →
        ((placementProcess inst d₁ (16 * d₁)).toOuterMeasure
          {h | ∃ j, placementFinalState h j = none}).toReal ≤ (n : ℝ) ^ (-(γ + 2)) →
        ((placementProcess inst d₂ (16 * d₂)).toOuterMeasure
          {h | ∃ j, placementFinalState h j = none}).toReal ≤ (n : ℝ) ^ (-(γ + 2)) := by
      rintro _ _ _ _ _ rfl h; exact h
    have hplH1 := hsubst instH hd_eq_pl hplH.1
    have hplL1 := hsubst instL hd_eq_pl hplL.1
    -- Condition on `trH` (bad if `∃ j, placementFinalState trH j = none`, prob `≤ n^(-(γ + 2))`)
    refine (pmf_toReal_bind_le_of_bad (placementProcess instH d T_rounds) _ BadRes
      {trH | ∃ j, placementFinalState trH j = none} (bound := 3 * (n : ℝ) ^ (-(γ + 2)))
      (by positivity) fun trH htrH => ?_).trans (by linarith [hplH1])
    -- Condition on `trL` (bad if `∃ j, placementFinalState trL j = none`, prob `≤ n^(-(γ + 2))`)
    refine (pmf_toReal_bind_le_of_bad (placementProcess instL d T_rounds) _ BadRes
      {trL | ∃ j, placementFinalState trL j = none} (bound := 2 * (n : ℝ) ^ (-(γ + 2)))
      (by positivity) fun trL htrL => ?_).trans (by linarith [hplL1])
    simp only [Set.mem_ofPred_eq] at htrH htrL
    rw [ite_eq_right (by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact htrH h
      · exact htrL h)]
    -- Now on the fast path (`map` over `piFin` of `shiftedGeometricPMF`)!
    rw [PMF.toOuterMeasure_map_apply]
    let C_bucket : Fin B → List Record := fun b =>
      A.filter (fun r => !isHeavy (key r) && (bucket (key r) == b))
    let p_bucket : Fin B → I := fun b =>
      if hm : 1 ≤ (C_bucket b).length then
        (exists_collisionFree_twoUniversal key (C_bucket b) hm hK).choose_spec.choose
      else 1
    have hp_half : ∀ b : Fin B, (1 / 2 : ℝ) ≤ (p_bucket b : ℝ) := by
      intro b
      dsimp only [p_bucket]
      split_ifs with hm
      · exact (exists_collisionFree_twoUniversal key (C_bucket b) hm hK).choose_spec.choose_spec.2
      · norm_num
    -- Deterministic cost bounds for Phase 1, Heavy Phase 2, and Packing
    have hlog_n_le : (logDepth n : ℝ) ≤ 4 * Real.log (n : ℝ) := logDepth_le_real hn3
    have hS_le_n : sampleCount Finset.univ ω ≤ n := by
      simpa using sampleCount_le_card (Finset.univ : Finset (Fin n)) ω
    have hS_r : (sampleCount Finset.univ ω : ℝ) ≤ (3 / 2 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) := by
      rw [hp_eq, mul_one_div] at hS_lt; linarith only [hS_lt]
    set T_space := Nat.ceil (totalAllocatedSpace keyFn bucket p_s c_under' α_slack τ ω)
    obtain ⟨hwork_p1, hdepth_p1, hpack_work, hpack_depth, hlog_p5_1, hlog_p5_2, hlog_p5_3⟩ :=
      semisort_p1_pack_bounds hn8 hS_le_n hS_r hT_space_le hlog_ge1
    have hlog_pows :
        (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 5 ∧
        Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 5 ∧
        (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 5 :=
      ⟨hlog_p5_1, hlog_p5_2, hlog_p5_3⟩
    have hH_work : (if (H_list.length : ℝ) < (n : ℝ) / Real.log (n : ℝ) then
          (2 * H_list.length * logDepth H_list.length + 1 : ℕ)
        else (T_rounds * numBlocks (heavyIndices keyFn τ ω).card d + 1 : ℕ) : ℝ) ≤
          20 * (n : ℝ) := by
      split_ifs with hsm
      · have hH_le : H_list.length ≤ n := List.length_filter_le _ _
        have hlog_H : (logDepth H_list.length : ℝ) ≤ 4 * Real.log (n : ℝ) := by
          have hm : logDepth H_list.length ≤ logDepth n := by
            rw [logDepth_eq, logDepth_eq]
            exact Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.add_le_add_right hH_le 1)) 1
          exact le_trans (by exact_mod_cast hm) hlog_n_le
        have hprod : 2 * (H_list.length : ℝ) * (logDepth H_list.length : ℝ) ≤ 8 * (n : ℝ) := by
          calc 2 * (H_list.length : ℝ) * (logDepth H_list.length : ℝ)
              ≤ 2 * ((n : ℝ) / Real.log (n : ℝ)) * (4 * Real.log (n : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hsm.le zero_le_two) hlog_H
                  (Nat.cast_nonneg _) (by positivity)
            _ = 8 * (n : ℝ) := by field_simp; ring
        push_cast; linarith only [hprod, hn_ge8_r]
      · have hd_le_H : d ≤ (heavyIndices keyFn τ ω).card := by
          have h1 : (n : ℝ) / Real.log (n : ℝ) ≤ ((heavyIndices keyFn τ ω).card : ℝ) := by
            rw [← hH_len_eq]; exact not_lt.mp hsm
          exact_mod_cast hd_le_nlog.trans h1
        have h16 : T_rounds * numBlocks (heavyIndices keyFn τ ω).card d ≤
            16 * (heavyIndices keyFn τ ω).card := by
          have h := (hplH.2 (hd_eq_pl ▸ hd_le_H)).2
          dsimp only [T_rounds]; rwa [hd_eq_pl] at h
        have h16_r : ((T_rounds * numBlocks (heavyIndices keyFn τ ω).card d : ℕ) : ℝ) ≤
            16 * (n : ℝ) := by
          exact_mod_cast h16.trans (Nat.mul_le_mul_left 16 hH_card_le)
        push_cast at h16_r ⊢; linarith only [h16_r, hn_ge8_r]
    have hH_depth : (if (H_list.length : ℝ) < (n : ℝ) / Real.log (n : ℝ) then
          (2 * logDepth H_list.length : ℕ) else (T_rounds * logDepth n + 1 : ℕ) : ℝ) ≤
        65 * (γ + 4) * (Real.log (n : ℝ)) ^ 2 := by
      split_ifs with hsm
      · have hH_le : H_list.length ≤ n := List.length_filter_le _ _
        have hlog_H : (logDepth H_list.length : ℝ) ≤ 4 * Real.log (n : ℝ) := by
          have hm : logDepth H_list.length ≤ logDepth n := by
            rw [logDepth_eq, logDepth_eq]
            exact Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.add_le_add_right hH_le 1)) 1
          exact le_trans (by exact_mod_cast hm) hlog_n_le
        push_cast
        have : 8 * Real.log (n : ℝ) ≤ 65 * (γ + 4) * (Real.log (n : ℝ)) ^ 2 := by
          nlinarith only [hγ, hlog_ge1, hlog_pos]
        linarith only [hlog_H, this]
      · push_cast
        have hTd : (T_rounds : ℝ) ≤ 16 * (γ + 4) * Real.log (n : ℝ) := by
          dsimp only [T_rounds]; push_cast; linarith only [hd_r]
        have hmul : (T_rounds : ℝ) * (logDepth n : ℝ) ≤
            64 * (γ + 4) * (Real.log (n : ℝ)) ^ 2 := by
          calc (T_rounds : ℝ) * (logDepth n : ℝ)
              ≤ (16 * (γ + 4) * Real.log (n : ℝ)) * (4 * Real.log (n : ℝ)) :=
                mul_le_mul hTd hlog_n_le (Nat.cast_nonneg _) (by positivity)
            _ = 64 * (γ + 4) * (Real.log (n : ℝ)) ^ 2 := by ring
        nlinarith only [hmul, hγ, hlog_ge1]
    -- Branch on `lightSmall` (`|L| < n / log n` vs `|L| ≥ n / log n`)
    by_cases hLsm : (L_list.length : ℝ) < (n : ℝ) / Real.log (n : ℝ)
    · -- Deterministic light comparison sort (`0` failure probability!)
      have hL_le : L_list.length ≤ n := List.length_filter_le _ _
      have hlog_L : (logDepth L_list.length : ℝ) ≤ 4 * Real.log (n : ℝ) := by
        have hm : logDepth L_list.length ≤ logDepth n := by
          rw [logDepth_eq, logDepth_eq]
          exact Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.add_le_add_right hL_le 1)) 1
        exact le_trans (by exact_mod_cast hm) hlog_n_le
      have hL_work : ((2 * L_list.length * logDepth L_list.length + 1 : ℕ) : ℝ) ≤ 9 * (n : ℝ) := by
        have hprod : 2 * (L_list.length : ℝ) * (logDepth L_list.length : ℝ) ≤ 8 * (n : ℝ) := by
          calc 2 * (L_list.length : ℝ) * (logDepth L_list.length : ℝ)
              ≤ 2 * ((n : ℝ) / Real.log (n : ℝ)) * (4 * Real.log (n : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hLsm.le zero_le_two) hlog_L
                  (Nat.cast_nonneg _) (by positivity)
            _ = 8 * (n : ℝ) := by field_simp; ring
        push_cast; linarith
      refine (pmf_toReal_mono _ (show _ ⊆ (∅ : Set (Fin B → ℕ)) from fun X hX => ?_)).trans ?_
      · exfalso
        have hLsm' : ((A.filter fun r =>
            !decide (τ ≤ (keySampleCount keyFn (key r) ω : ℝ))).length : ℝ) <
            (A.length : ℝ) / Real.log (A.length : ℝ) := hLsm
        simp only [Set.mem_preimage, BadRes, Set.mem_ofPred_eq, WorkDepth.seq_work,
          WorkDepth.seq_depth, decide_eq_true_eq] at hX
        rw [ite_eq_left hLsm'] at hX
        apply hX
        have hAlen_n : A.length = n := rfl
        constructor
        · push_cast at hwork_p1 hH_work hL_work hpack_work ⊢
          dsimp only [C_W, L_list, H_list, isHeavy, keyFn, T_space] at hH_work hL_work hpack_work ⊢
          simp only [hAlen_n] at hH_work hL_work hpack_work ⊢
          have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
          by_cases hHsm : ((A.filter fun r =>
              decide (τ ≤ (keySampleCount keyFn (key r) ω : ℝ))).length : ℝ) <
              (n : ℝ) / Real.log (n : ℝ)
          · rw [ite_eq_left hHsm] at hH_work ⊢
            dsimp only at hH_work ⊢
            push_cast at hH_work ⊢
            nlinarith only [hwork_p1, hH_work, hL_work, hpack_work, hn_pos, hK_nn]
          · rw [ite_eq_right hHsm] at hH_work ⊢
            dsimp only at hH_work ⊢
            push_cast at hH_work ⊢
            nlinarith only [hwork_p1, hH_work, hL_work, hpack_work, hn_pos, hK_nn]
        · push_cast at hdepth_p1 hH_depth hpack_depth ⊢
          dsimp only [L_list, H_list, isHeavy, keyFn, T_space] at hH_depth hlog_L hpack_depth ⊢
          simp only [hAlen_n] at hH_depth hlog_L hpack_depth ⊢
          have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 (Nat.ceil C_T + 3) : ℝ) := Nat.cast_nonneg _
          have hbig : 28 * Real.log (n : ℝ) + 65 * (γ + 4) * (Real.log (n : ℝ)) ^ 2 +
              2 * (4 * Real.log (n : ℝ)) +
              (16 * Real.log (n : ℝ) + 4 * (Nat.clog 2 (Nat.ceil C_T + 3) : ℝ)) ≤
              C_D * (Real.log (n : ℝ)) ^ 5 := by
            have hK_term : (0 : ℝ) ≤ 12 * (K : ℝ) * C_4 * (2 * (γ + 3) + 2) := by positivity
            dsimp only [C_D]
            nlinarith only [hlog_pows.1, hlog_pows.2.1, hlog_pows.2.2, hγ, hclog_nn, hK_term]
          by_cases hHsm : ((A.filter fun r =>
              decide (τ ≤ (keySampleCount keyFn (key r) ω : ℝ))).length : ℝ) <
              (n : ℝ) / Real.log (n : ℝ)
          · rw [ite_eq_left hHsm] at hH_depth ⊢
            dsimp only at hH_depth ⊢
            push_cast at hH_depth ⊢
            linarith only [hdepth_p1, hH_depth, hlog_L, hpack_depth, hbig]
          · rw [ite_eq_right hHsm] at hH_depth ⊢
            dsimp only at hH_depth ⊢
            push_cast at hH_depth ⊢
            linarith only [hdepth_p1, hH_depth, hlog_L, hpack_depth, hbig]
      · rw [measure_empty, ENNReal.toReal_zero]
        positivity
    · -- Heavy light-bucket branch: `|L| ≥ n / log n`, apply Lemma 3.5 + max-attempts bound!
      have hL_ge : (n : ℝ) / Real.log (n : ℝ) ≤ (L_list.length : ℝ) := not_lt.mp hLsm
      have hC_len_eq : ∀ b : Fin B, (C_bucket b).length = lightBucketSize keyFn τ ω T_tab b := by
        intro b
        dsimp only [C_bucket, isHeavy, bucket]
        rw [lightBucketSize_eq_card_filter, filter_list_length_eq_card]
        congr 1; ext i; simp [keyFn, not_le]
      have hsum_C : ∑ b : Fin B, (C_bucket b).length = L_list.length := by
        have hperm := parCountingSort_perm (fun r => bucket (key r)) L_list
        have hlen := hperm.length_eq
        rw [parCountingSort_val] at hlen
        simp only [List.length_flatten, List.map_map] at hlen
        have hsum_list : ((List.finRange B).map
            (fun b => (L_list.filter (fun r => bucket (key r) == b)).length)).sum =
            ∑ b : Fin B, (C_bucket b).length := by
          rw [← Fin.sum_univ_def]
          refine Finset.sum_congr rfl fun b _ => ?_
          have heq : L_list.filter (fun r => bucket (key r) == b) = C_bucket b := by
            simp [L_list, C_bucket, List.filter_filter, Bool.and_comm]
          rw [heq]
        rw [← hsum_list]
        simpa [Function.comp_def] using hlen
      have hNl5 : N_l5 ≤ n := le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) hA_len
      have hm_le : ∀ b : Fin B, ((C_bucket b).length : ℝ) ≤ C_4 * (Real.log (n : ℝ)) ^ 4 := by
        intro b; rw [hC_len_eq b]; exact hbuck_le b
      have hwork_tail := hL5 hB_pos_nat (fun b => (C_bucket b).length) p_bucket hNl5 hp_half hm_le
        (by rw [hsum_C]; exact hL_ge)
      let R : ℕ := Nat.ceil ((γ + 3) * Real.log (n : ℝ) / Real.log 2)
      have hR_tail := light_max_attempts_tail p_bucket hp_half R
      have hR_le_pow : (B : ℝ) * (1 / 2 : ℝ) ^ R ≤ (n : ℝ) ^ (-(γ + 2)) := by
        have hlog2_pos : 0 < Real.log 2 := by linarith
        have hR_ge : (γ + 3) * Real.log (n : ℝ) / Real.log 2 ≤ (R : ℝ) := Nat.le_ceil _
        have hpow_le : (1 / 2 : ℝ) ^ R ≤ (n : ℝ) ^ (-(γ + 3)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            Real.rpow_def_of_pos hn_pos]
          refine Real.exp_le_exp.mpr ?_
          have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
            rw [one_div, Real.log_inv]
          rw [hloghalf]
          have := (div_le_iff₀ hlog2_pos).mp hR_ge
          linarith
        calc (B : ℝ) * (1 / 2 : ℝ) ^ R
            ≤ (n : ℝ) * (n : ℝ) ^ (-(γ + 3)) :=
              mul_le_mul (by exact_mod_cast hB_le_n) hpow_le (by positivity) hn_pos.le
          _ = (n : ℝ) ^ (-(γ + 2)) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos]; congr 1; ring
      -- Show bad `X` event is covered by `{3 |L| ≤ ∑ m_b X_b} ∪ {∃ b, R + 1 ≤ X b}`
      refine (pmf_toReal_mono _ (show _ ⊆
          {X : Fin B → ℕ | 3 * ((∑ b : Fin B, (C_bucket b).length : ℕ) : ℝ) ≤
            ∑ b : Fin B, ((C_bucket b).length : ℝ) * (X b : ℝ)} ∪
          {X : Fin B → ℕ | ∃ b : Fin B, R + 1 ≤ X b} from fun X hX => ?_)).trans
        ((pmf_toReal_union_le _ _ _).trans ?_)
      · by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists] at hnot
        rcases hnot with ⟨hW_lt, hR_lt⟩
        have hX_le : ∀ b : Fin B, X b ≤ R := fun b => Nat.lt_succ_iff.mp (hR_lt b)
        have hLsm' : ¬(((A.filter fun r =>
            !decide (τ ≤ (keySampleCount keyFn (key r) ω : ℝ))).length : ℝ) <
            (A.length : ℝ) / Real.log (A.length : ℝ)) := hLsm
        simp only [Set.mem_preimage, BadRes, Set.mem_ofPred_eq, WorkDepth.seq_work,
          WorkDepth.seq_depth, decide_eq_true_eq] at hX
        rw [ite_eq_right hLsm'] at hX
        simp only [WorkDepth.seq_work, WorkDepth.seq_depth, WorkDepth.par_work,
          WorkDepth.par_depth] at hX
        apply hX
        have hAlen_n : A.length = n := rfl
        constructor
        · -- Total work `≤ C_W * n`
          have hd_le_L : d ≤ (lightIndices keyFn τ ω).card := by
            have h1 : (n : ℝ) / Real.log (n : ℝ) ≤ ((lightIndices keyFn τ ω).card : ℝ) := by
              rw [← hL_len_eq]; exact hL_ge
            exact_mod_cast hd_le_nlog.trans h1
          have hplL_work : ((T_rounds * numBlocks (lightIndices keyFn τ ω).card d : ℕ) : ℝ) ≤
              16 * (n : ℝ) := by
            have h16 : T_rounds * numBlocks (lightIndices keyFn τ ω).card d ≤
                16 * (lightIndices keyFn τ ω).card := by
              have h := (hplL.2 (hd_eq_pl ▸ hd_le_L)).2
              dsimp only [T_rounds]; rwa [hd_eq_pl] at h
            exact_mod_cast h16.trans (Nat.mul_le_mul_left 16 hL_card_le)
          have hloc_work : ((∑ b : Fin B,
              (if (C_bucket b).length = 0 then WorkDepth.zero
                else ⟨X b * (K * (8 * (C_bucket b).length + 1)),
                  X b * (K * (2 * (C_bucket b).length + 1))⟩).work : ℕ) : ℝ) ≤
              27 * (K : ℝ) * (n : ℝ) :=
            semisort_loc_work_le (fun b => (C_bucket b).length) X
              (hsum_C.trans_le (List.length_filter_le _ A)) hW_lt
          push_cast at hwork_p1 hH_work hplL_work hloc_work hpack_work ⊢
          dsimp only [C_W, H_list, C_bucket, isHeavy, bucket, keyFn, T_space]
            at hH_work hloc_work hpack_work ⊢
          simp only [hAlen_n] at hH_work hplL_work hloc_work hpack_work ⊢
          by_cases hHsm : ((A.filter fun r =>
              decide (τ ≤ (keySampleCount keyFn (key r) ω : ℝ))).length : ℝ) <
              (n : ℝ) / Real.log (n : ℝ)
          · rw [ite_eq_left hHsm] at hH_work ⊢
            dsimp only at hH_work ⊢
            push_cast at hH_work ⊢
            linarith only [hwork_p1, hH_work, hplL_work, hloc_work, hpack_work, hn_ge8_r]
          · rw [ite_eq_right hHsm] at hH_work ⊢
            dsimp only at hH_work ⊢
            push_cast at hH_work ⊢
            linarith only [hwork_p1, hH_work, hplL_work, hloc_work, hpack_work, hn_ge8_r]
        · -- Total depth `≤ C_D * (log n)^5`
          have hR_le_r : (R : ℝ) ≤ (2 * (γ + 3) + 2) * Real.log (n : ℝ) := by
            have hceil := Nat.ceil_lt_add_one (show 0 ≤ (γ + 3) * Real.log (n : ℝ) / Real.log 2
              by positivity)
            have hdiv : (γ + 3) * Real.log (n : ℝ) / Real.log 2 ≤
              2 * (γ + 3) * Real.log (n : ℝ) := by
              rw [div_le_iff₀ (by linarith only [hlog2_ge])]
              have h1 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith only [hlog2_ge]
              have h2 : (0 : ℝ) ≤ (γ + 3) * Real.log (n : ℝ) := by positivity
              nlinarith only [h1, h2]
            dsimp only [R]; linarith only [hceil, hdiv, hlog_ge1]
          have hsup_le : ((Finset.univ.sup (fun b : Fin B =>
              (if (C_bucket b).length = 0 then WorkDepth.zero
                else ⟨X b * (K * (8 * (C_bucket b).length + 1)),
                  X b * (K * (2 * (C_bucket b).length + 1))⟩).depth) : ℕ) : ℝ) ≤
              3 * (K : ℝ) * C_4 * (2 * (γ + 3) + 2) * (Real.log (n : ℝ)) ^ 5 :=
            semisort_loc_depth_le (fun b => (C_bucket b).length) X hlog_pos.le hC4_pos
              (by linarith only [hγ]) hX_le hR_le_r hm_le
          have hfork_le : (WorkDepth.forkDepth (Fintype.card (Fin B)) : ℝ) ≤
              4 * Real.log (n : ℝ) := by
            have hf : WorkDepth.forkDepth (Fintype.card (Fin B)) ≤ logDepth n := by
              rw [WorkDepth.forkDepth_eq, logDepth_eq, Fintype.card_fin]
              have hmax : max B 1 ≤ n + 1 :=
                max_le (hB_le_n.trans (Nat.le_succ n)) (Nat.le_add_left 1 n)
              exact (Nat.clog_mono_right 2 hmax).trans (Nat.le_succ _)
            exact le_trans (by exact_mod_cast hf) hlog_n_le
          have hplL_depth : ((T_rounds * logDepth n + 1 : ℕ) : ℝ) ≤
              65 * (γ + 4) * (Real.log (n : ℝ)) ^ 2 := by
            push_cast
            have hTd : (T_rounds : ℝ) ≤ 16 * (γ + 4) * Real.log (n : ℝ) := by
              dsimp only [T_rounds]; push_cast; linarith
            have hmul : (T_rounds : ℝ) * (logDepth n : ℝ) ≤
                64 * (γ + 4) * (Real.log (n : ℝ)) ^ 2 := by
              calc (T_rounds : ℝ) * (logDepth n : ℝ)
                  ≤ (16 * (γ + 4) * Real.log (n : ℝ)) * (4 * Real.log (n : ℝ)) :=
                    mul_le_mul hTd hlog_n_le (Nat.cast_nonneg _) (by positivity)
                _ = 64 * (γ + 4) * (Real.log (n : ℝ)) ^ 2 := by ring
            nlinarith only [hmul, hγ, hlog_ge1]
          push_cast at hdepth_p1 hH_depth hplL_depth hsup_le hfork_le hpack_depth ⊢
          dsimp only [H_list, C_bucket, isHeavy, bucket, keyFn, T_space]
            at hH_depth hsup_le hpack_depth ⊢
          simp only [hAlen_n] at hH_depth hplL_depth hsup_le hfork_le hpack_depth ⊢
          have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 (Nat.ceil C_T + 3) : ℝ) := Nat.cast_nonneg _
          have hK_nn : (0 : ℝ) ≤ (K : ℝ) * C_4 * (2 * (γ + 3) + 2) := by positivity
          have hbig : 28 * Real.log (n : ℝ) + 65 * (γ + 4) * (Real.log (n : ℝ)) ^ 2 +
              (65 * (γ + 4) * (Real.log (n : ℝ)) ^ 2 +
                (3 * (K : ℝ) * C_4 * (2 * (γ + 3) + 2) * (Real.log (n : ℝ)) ^ 5 +
                  4 * Real.log (n : ℝ))) +
              (16 * Real.log (n : ℝ) + 4 * (Nat.clog 2 (Nat.ceil C_T + 3) : ℝ)) ≤
              C_D * (Real.log (n : ℝ)) ^ 5 := by
            dsimp only [C_D]
            nlinarith only [hlog_pows.1, hlog_pows.2.1, hlog_pows.2.2, hγ, hclog_nn, hK_nn]
          by_cases hHsm : ((A.filter fun r =>
              decide (τ ≤ (keySampleCount keyFn (key r) ω : ℝ))).length : ℝ) <
              (n : ℝ) / Real.log (n : ℝ)
          · rw [ite_eq_left hHsm] at hH_depth ⊢
            dsimp only at hH_depth ⊢
            push_cast at hH_depth ⊢
            linarith only [hdepth_p1, hH_depth, hplL_depth, hsup_le, hfork_le, hpack_depth, hbig]
          · rw [ite_eq_right hHsm] at hH_depth ⊢
            dsimp only at hH_depth ⊢
            push_cast at hH_depth ⊢
            linarith only [hdepth_p1, hH_depth, hplL_depth, hsup_le, hfork_le, hpack_depth, hbig]
      · refine (add_le_add hwork_tail (hR_tail.trans hR_le_pow)).trans ?_
        linarith only []
  -- Combine outer and inner failure probabilities
  calc (alg.toOuterMeasure BadRes).toReal
      ≤ ((sampleTabPMF n c_tab α w p_s).toOuterMeasure BadOuter).toReal +
          4 * (n : ℝ) ^ (-(γ + 2)) := hmain
    _ ≤ 8 * (n : ℝ) ^ (-(γ + 2)) := by linarith only [hBadOuter_le]
    _ = 8 * (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-γ) := by
        rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
    _ ≤ 1 * (n : ℝ) ^ (-γ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsq : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
          rw [Real.rpow_neg hn_pos.le, ← Real.rpow_natCast]; norm_num
        rw [hsq]
        have : (8 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_ge8_r]
        have hmul : 8 * ((n : ℝ) ^ 2)⁻¹ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right this (by positivity)
        rwa [mul_inv_cancel₀ (pow_ne_zero 2 hn_pos.ne')] at hmul
    _ = (n : ℝ) ^ (-γ) := one_mul _

end Papers.arxiv_2603_00898
