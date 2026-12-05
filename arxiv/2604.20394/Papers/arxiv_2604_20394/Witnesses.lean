module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Hoa T. Vu, "Nearly Optimal Bounds
   for Computing Decision Tree Splits in Data Streams", arXiv:2604.20394,
   https://arxiv.org/abs/2604.20394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2604_20394.Algorithms
public import Papers.arxiv_2604_20394.Defs
public import Papers.arxiv_2604_20394.DyadicCountMin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Joint-Hypothesis Witnesses for `arXiv:2604.20394`

Unconditional, non-degenerate finite-memory streaming witnesses showing that all hypotheses of the
main upper- and lower-bound theorems (`one_pass_regression_algorithm`, `one_pass_gini_algorithm`,
`lb_regression`, `lb_regression_nat`, `lb_misclassification`, and `lb_gini`) are jointly inhabited
on intended-domain streaming algorithms.

## Main results

* `nonvacuity_lb_misclassification`: exact histogram streaming witness for `lb_misclassification`.
* `nonvacuity_lb_regression`: grid-quantized histogram streaming witness for real-labeled
  `lb_regression`.
* `nonvacuity_gini_upper_and_lower`: concrete witness via `tunedGiniRandom` jointly inhabiting
  `one_pass_gini_algorithm` and `lb_gini`.
* `nonvacuity_regression_upper_and_lower`: concrete witness via `tunedRegressionRandom` jointly
  inhabiting `tunedRegressionRandom_solves_and_space` and `lb_regression_nat`.
-/

public section

namespace Papers.arxiv_2604_20394

open Cslib.Streaming

/-- Exact finite-memory histogram streaming algorithm on a finite domain `Fin N × α`
(`[Fintype α]`), storing exact multiplicities `(x, y) ↦ count` in
`SpaceLE m (N * |α| * ⌈log₂(m + 1)⌉)` bits and reconstructing a permutation of the input stream to
evaluate any permutation-invariant objective exactly. -/
private noncomputable def exactHistAlg (N : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (chooseSplit : List (Fin N × α) → Fin (N + 1)) :
    Algorithm (Fin N × α → ℕ) (Fin N × α) (Fin (N + 1)) where
  init := fun _ ↦ 0
  update := fun cnt p ↦ Function.update cnt p (cnt p + 1)
  output := fun cnt ↦
    chooseSplit ((Finset.univ.toList).flatMap fun p : Fin N × α ↦ List.replicate (cnt p) p)

private theorem exactHistAlg_state_le {N : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (chooseSplit : List (Fin N × α) → Fin (N + 1))
    (s : List (Fin N × α)) (p : Fin N × α) :
    (exactHistAlg N α chooseSplit).state s p = s.count p := by
  induction s using List.reverseRecOn with
  | nil => simp [Algorithm.state, Algorithm.stateFrom, exactHistAlg]
  | append_singleton s a ih =>
    rw [Algorithm.state_append]
    change Function.update ((exactHistAlg N α chooseSplit).state s) a
      ((exactHistAlg N α chooseSplit).state s a + 1) p = (s ++ [a]).count p
    rw [List.count_append, List.count_singleton]
    by_cases h : p = a
    · subst h; simp [Function.update_self, ih]
    · simp [Function.update_of_ne h, ih, Ne.symm h]

private theorem exactHistAlg_reconstruct_perm {N : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (chooseSplit : List (Fin N × α) → Fin (N + 1)) (s : List (Fin N × α)) :
    ((Finset.univ.toList).flatMap fun p : Fin N × α ↦
      List.replicate ((exactHistAlg N α chooseSplit).state s p) p).Perm s := by
  rw [List.perm_iff_count]
  intro q
  rw [← exactHistAlg_state_le chooseSplit s q]
  have haux : ∀ (L : List (Fin N × α)), L.Nodup →
      (L.flatMap fun p ↦ List.replicate ((exactHistAlg N α chooseSplit).state s p) p).count q =
      if q ∈ L then (exactHistAlg N α chooseSplit).state s q else 0 := by
    intro L hnod
    induction L with
    | nil => simp
    | cons p ps ih =>
      rw [List.nodup_cons] at hnod
      rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hnod.2]
      by_cases hpq : p = q
      · subst hpq; simp [hnod.1]
      · simp [hpq, Ne.symm hpq]
  have h := haux Finset.univ.toList (Finset.nodup_toList _)
  simpa using h

private theorem exactHistAlg_spaceLE {N m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (chooseSplit : List (Fin N × α) → Fin (N + 1)) :
    (exactHistAlg N α chooseSplit).SpaceLE m (N * Fintype.card α * Nat.clog 2 (m + 1)) := by
  let φ : (Fin N × α → ℕ) → (Fin N × α → Fin (m + 1)) := fun cnt p ↦
    if h : cnt p < m + 1 then ⟨cnt p, h⟩ else ⟨0, Nat.succ_pos m⟩
  refine spaceLE_of_injOn_fintype φ ?_ ?_
  · rintro q₁ ⟨s₁, hs₁, rfl⟩ q₂ ⟨s₂, hs₂, rfl⟩ hφ
    funext p
    have h1 : (exactHistAlg N α chooseSplit).state s₁ p < m + 1 := by
      rw [exactHistAlg_state_le]; exact Nat.lt_succ_of_le ((List.count_le_length).trans hs₁)
    have h2 : (exactHistAlg N α chooseSplit).state s₂ p < m + 1 := by
      rw [exactHistAlg_state_le]; exact Nat.lt_succ_of_le ((List.count_le_length).trans hs₂)
    have hp := congrFun hφ p
    simp only [φ, dite_eq_left h1, dite_eq_left h2, Fin.mk.injEq] at hp
    exact hp
  · simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_comm (N * Fintype.card α), pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1)) _

private theorem regressionLoss_perm {N : ℕ} {s₁ s₂ : List (Fin N × ℝ)} (hp : s₁.Perm s₂)
    (j : Fin (N + 1)) : regressionLoss s₁ j = regressionLoss s₂ j := by
  have hrc : ∀ {l₁ l₂ : List (Fin N × ℝ)}, l₁.Perm l₂ → ∀ a b,
      rangeCount l₁ a b = rangeCount l₂ a b := by
    intro l₁ l₂ h a b
    induction h with
    | nil => rfl
    | cons x _ ih => rw [rangeCount_cons, rangeCount_cons, ih]
    | swap x y l => rw [rangeCount_cons, rangeCount_cons, rangeCount_cons, rangeCount_cons]; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hrf : ∀ {l₁ l₂ : List (Fin N × ℝ)}, l₁.Perm l₂ → ∀ a b,
      rangeFirstMoment l₁ a b = rangeFirstMoment l₂ a b := by
    intro l₁ l₂ h a b
    induction h with
    | nil => rfl
    | cons x _ ih => rw [rangeFirstMoment_cons, rangeFirstMoment_cons, ih]
    | swap x y l =>
      rw [rangeFirstMoment_cons, rangeFirstMoment_cons, rangeFirstMoment_cons,
        rangeFirstMoment_cons]
      ring
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hrs : ∀ {l₁ l₂ : List (Fin N × ℝ)}, l₁.Perm l₂ → ∀ a b,
      rangeSecondMoment l₁ a b = rangeSecondMoment l₂ a b := by
    intro l₁ l₂ h a b
    induction h with
    | nil => rfl
    | cons x _ ih => rw [rangeSecondMoment_cons, rangeSecondMoment_cons, ih]
    | swap x y l =>
      rw [rangeSecondMoment_cons, rangeSecondMoment_cons, rangeSecondMoment_cons,
        rangeSecondMoment_cons]
      ring
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hsse : ∀ a b, rangeSSE s₁ a b = rangeSSE s₂ a b := by
    intro a b
    rw [rangeSSE_eq_secondMoment_sub_sq_div, rangeSSE_eq_secondMoment_sub_sq_div,
      hrc hp a b, hrf hp a b, hrs hp a b]
  rcases Nat.eq_zero_or_pos s₁.length with h0 | hpos
  · have hnil1 : s₁ = [] := List.eq_nil_of_length_eq_zero h0
    have hnil2 : s₂ = [] := List.eq_nil_of_length_eq_zero (hp.length_eq.symm.trans h0)
    rw [hnil1, hnil2]
  · have hpos2 : 0 < s₂.length := hp.length_eq ▸ hpos
    have h1 := mul_regressionLoss_eq_sse_add_sse hpos j
    have h2 := mul_regressionLoss_eq_sse_add_sse hpos2 j
    have hne : (s₁.length : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [← hp.length_eq, ← hsse 0 j.val, ← hsse j.val N] at h2
    exact mul_left_cancel₀ hne (h1.trans h2.symm)

private theorem regressionOpt_perm {N : ℕ} {s₁ s₂ : List (Fin N × ℝ)} (hp : s₁.Perm s₂) :
    regressionOpt s₁ = regressionOpt s₂ := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_regressionOpt_split s₂
    rw [← hj, ← regressionLoss_perm hp j]; exact regressionOpt_le s₁ j
  · obtain ⟨j, hj⟩ := exists_regressionOpt_split s₁
    rw [← hj, regressionLoss_perm hp j]; exact regressionOpt_le s₂ j

/-- Perturbation bound for `rangeSSE` when all labels lie in `[0, M]` and corresponding stream
elements differ in label by at most `δ`. -/
private theorem abs_rangeSSE_sub_le_of_label_dist {N : ℕ} {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (t : List (Fin N × Set.Icc (0 : ℝ) M)) (q : Set.Icc (0 : ℝ) M → ℝ)
    (hq_mem : ∀ y, 0 ≤ q y ∧ q y ≤ M) (hq_dist : ∀ y, |q y - y.1| ≤ δ) (a b : ℕ) :
    |rangeSSE (t.map fun p ↦ (p.1, q p.2)) a b - rangeSSE (liftIccStream t) a b| ≤
      (rangeCount (liftIccStream t) a b : ℝ) * (2 * M * δ) := by
  set t' : List (Fin N × ℝ) := t.map fun p ↦ (p.1, q p.2)
  set t₀ : List (Fin N × ℝ) := liftIccStream t
  have hsum_bound : ∀ c : ℝ, 0 ≤ c → c ≤ M →
      |((rangeLabels t' a b).map fun y ↦ (y - c) ^ 2).sum -
        ((rangeLabels t₀ a b).map fun y ↦ (y - c) ^ 2).sum| ≤
        (rangeCount t₀ a b : ℝ) * (2 * M * δ) := by
    intro c hc0 hcM
    rw [rangeLabels_map_sq_sub_sum, rangeLabels_map_sq_sub_sum]
    change |((t.map fun p ↦ (p.1, q p.2)).map fun p ↦
        if a ≤ p.1.val ∧ p.1.val < b then (p.2 - c) ^ 2 else 0).sum -
        ((liftIccStream t).map fun p ↦
          if a ≤ p.1.val ∧ p.1.val < b then (p.2 - c) ^ 2 else 0).sum| ≤
      (rangeCount (liftIccStream t) a b : ℝ) * (2 * M * δ)
    induction t with
    | nil =>
      rw [liftIccStream_nil]
      simp
    | cons p ps ih =>
      have hp0 : 0 ≤ p.2.1 := p.2.2.1
      have hpM : p.2.1 ≤ M := p.2.2.2
      have hq0 : 0 ≤ q p.2 := (hq_mem p.2).1
      have hqM : q p.2 ≤ M := (hq_mem p.2).2
      have hdiff_sq : |(q p.2 - c) ^ 2 - (p.2.1 - c) ^ 2| ≤ 2 * M * δ := by
        have hfac : (q p.2 - c) ^ 2 - (p.2.1 - c) ^ 2 =
            (q p.2 - p.2.1) * (q p.2 + p.2.1 - 2 * c) := by ring
        rw [hfac, abs_mul]
        have hsum_abs : |q p.2 + p.2.1 - 2 * c| ≤ 2 * M := by
          rw [abs_le]; constructor <;> linarith
        have hmul := mul_le_mul (hq_dist p.2) hsum_abs (abs_nonneg _) hδ
        linarith
      rw [liftIccStream_cons, List.map_cons, List.map_cons, List.map_cons, List.sum_cons,
        List.sum_cons, rangeCount_cons]
      by_cases h : a ≤ p.1.val ∧ p.1.val < b
      · simp only [h, and_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        have hre : ((q p.2 - c) ^ 2 +
              ((ps.map fun x ↦ (x.1, q x.2)).map fun x : Fin N × ℝ ↦
                if a ≤ x.1.val ∧ x.1.val < b then (x.2 - c) ^ 2 else 0).sum) -
            ((p.2.1 - c) ^ 2 +
              ((liftIccStream ps).map fun x : Fin N × ℝ ↦
                if a ≤ x.1.val ∧ x.1.val < b then (x.2 - c) ^ 2 else 0).sum) =
            ((q p.2 - c) ^ 2 - (p.2.1 - c) ^ 2) +
              (((ps.map fun x ↦ (x.1, q x.2)).map fun x : Fin N × ℝ ↦
                if a ≤ x.1.val ∧ x.1.val < b then (x.2 - c) ^ 2 else 0).sum -
              ((liftIccStream ps).map fun x : Fin N × ℝ ↦
                if a ≤ x.1.val ∧ x.1.val < b then (x.2 - c) ^ 2 else 0).sum) := by ring
        rw [hre]
        calc
          _ ≤ |(q p.2 - c) ^ 2 - (p.2.1 - c) ^ 2| +
              |((ps.map fun x ↦ (x.1, q x.2)).map fun x : Fin N × ℝ ↦
                if a ≤ x.1.val ∧ x.1.val < b then (x.2 - c) ^ 2 else 0).sum -
              ((liftIccStream ps).map fun x : Fin N × ℝ ↦
                if a ≤ x.1.val ∧ x.1.val < b then (x.2 - c) ^ 2 else 0).sum| := abs_add_le _ _
          _ ≤ 2 * M * δ + (rangeCount (liftIccStream ps) a b : ℝ) * (2 * M * δ) :=
            add_le_add hdiff_sq ih
          _ = (1 + (rangeCount (liftIccStream ps) a b : ℝ)) * (2 * M * δ) := by ring
      · simp only [h, ↓reduceIte, zero_add]
        exact ih
  have ht0_mem : ∀ p ∈ t₀, 0 ≤ p.2 ∧ p.2 ≤ M := liftIccStream_mem_Icc t
  have ht'_mem : ∀ p ∈ t', 0 ≤ p.2 ∧ p.2 ≤ M := by
    intro p hp
    simp only [t', List.mem_map] at hp
    rcases hp with ⟨r, -, rfl⟩
    exact hq_mem r.2
  have hm0 := rangeMean_mem_Icc hM t₀ ht0_mem a b
  have hm' := rangeMean_mem_Icc hM t' ht'_mem a b
  rw [abs_le]
  constructor
  · have hle := listSSE_le_sum_sq_sub (rangeLabels t₀ a b) (rangeMean t' a b)
    have hdiff := (abs_le.mp (hsum_bound (rangeMean t' a b) hm'.1 hm'.2)).1
    rw [rangeSSE_eq_listSSE, rangeSSE_eq_listSSE]
    have hmean' : ((rangeLabels t' a b).map fun y ↦ (y - rangeMean t' a b) ^ 2).sum =
        listSSE (rangeLabels t' a b) := by
      rw [rangeMean_eq_listMean, list_sum_sq_sub_eq_add_mul_sq]; ring
    linarith
  · have hle := listSSE_le_sum_sq_sub (rangeLabels t' a b) (rangeMean t₀ a b)
    have hdiff := (abs_le.mp (hsum_bound (rangeMean t₀ a b) hm0.1 hm0.2)).2
    rw [rangeSSE_eq_listSSE, rangeSSE_eq_listSSE]
    have hmean0 : ((rangeLabels t₀ a b).map fun y ↦ (y - rangeMean t₀ a b) ^ 2).sum =
        listSSE (rangeLabels t₀ a b) := by
      rw [rangeMean_eq_listMean, list_sum_sq_sub_eq_add_mul_sq]; ring
    linarith

/-- Non-vacuity witness for `lb_regression` (real `[0, M]` labels): at concrete `M = 2` and
`ε = 1 / 500 ≤ M² / 1000`, uniform grid quantization (`G = 8000`) composed with `exactHistAlg`
satisfies ALL hypotheses of `lb_regression` with explicit finite space `s`. -/
theorem nonvacuity_lb_regression :
    let M : ℝ := 2
    let ε : ℝ := 1 / 500
    let n : ℕ := Nat.floor (1 / (1000 * (ε / M ^ 2)))
    let N : ℕ := 2 * n + 1
    let m : ℕ := 201 * n ^ 2
    ∃ (σ : Type) (s : ℕ) (μ : Randomized σ (Fin N × Set.Icc (0 : ℝ) M) (Fin (N + 1))),
      0 < M ∧ 0 < ε ∧ ε ≤ M ^ 2 / 1000 ∧ μ.SpaceLE m s ∧
      μ.Solves (1 / 3)
        (fun t jHat ↦ regressionLoss (liftIccStream t) jHat ≤ regressionOpt (liftIccStream t) + ε)
        m := by
  intro M ε n N m
  have hM0 : 0 < M := by norm_num [M]
  have hε0 : 0 < ε := by norm_num [ε]
  have hε : ε ≤ M ^ 2 / 1000 := by norm_num [M, ε]
  let G : ℕ := 8000
  have hGpos : (0 : ℝ) < G := by norm_num [G]
  let quant : Set.Icc (0 : ℝ) M → Fin (G + 1) := fun y ↦
    ⟨Nat.floor ((G : ℝ) * y.1 / M), Nat.lt_succ_of_le (Nat.floor_le_of_le (by
      rw [div_le_iff₀ hM0]
      nlinarith [y.2.2, hGpos]))⟩
  let dequant : Fin (G + 1) → ℝ := fun k ↦ M * (k.val : ℝ) / (G : ℝ)
  let dqStream : List (Fin N × Fin (G + 1)) → List (Fin N × ℝ) := fun t ↦
    t.map fun p ↦ (p.1, dequant p.2)
  let chooseSplit : List (Fin N × Fin (G + 1)) → Fin (N + 1) := fun t ↦
    Classical.choose (exists_regressionOpt_split (dqStream t))
  let baseAlg := exactHistAlg N (Fin (G + 1)) chooseSplit
  let A := baseAlg.reduce [] (fun p : Fin N × Set.Icc (0 : ℝ) M ↦ (p.1, quant p.2)) id
  have hsp_base : baseAlg.SpaceLE (([] : List (Fin N × Fin (G + 1))).length + m)
      (N * Fintype.card (Fin (G + 1)) * Nat.clog 2 (m + 1)) := by
    simpa [baseAlg] using exactHistAlg_spaceLE (m := m) chooseSplit
  refine ⟨Fin N × Fin (G + 1) → ℕ, N * Fintype.card (Fin (G + 1)) * Nat.clog 2 (m + 1),
    PMF.pure A, hM0, hε0, hε,
    Randomized.spaceLE_pure (hsp_base.reduce [] _ id), ?_⟩
  refine (Randomized.solves_pure A fun t _ ↦ ?_).mono (by norm_num) le_rfl
  set tQ : List (Fin N × Fin (G + 1)) := t.map fun p ↦ (p.1, quant p.2)
  have hq_mem : ∀ y : Set.Icc (0 : ℝ) M, 0 ≤ dequant (quant y) ∧ dequant (quant y) ≤ M := by
    intro y
    refine ⟨by dsimp only [dequant]; positivity, ?_⟩
    dsimp only [dequant]
    rw [div_le_iff₀ hGpos]
    have hle : ((quant y).val : ℝ) ≤ G := by exact_mod_cast Nat.le_of_lt_succ (quant y).isLt
    nlinarith [hM0]
  have hq_dist : ∀ y : Set.Icc (0 : ℝ) M, |dequant (quant y) - y.1| ≤ M / (G : ℝ) := by
    intro y
    have hfl_le : ((Nat.floor ((G : ℝ) * y.1 / M) : ℕ) : ℝ) ≤ (G : ℝ) * y.1 / M :=
      Nat.floor_le (div_nonneg (mul_nonneg hGpos.le y.2.1) hM0.le)
    have hfl_gt : (G : ℝ) * y.1 / M - 1 < ((Nat.floor ((G : ℝ) * y.1 / M) : ℕ) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hupper : dequant (quant y) ≤ y.1 := by
      dsimp only [dequant, quant]
      rw [div_le_iff₀ hGpos]
      have h1 := (le_div_iff₀ hM0).mp hfl_le
      linarith
    have hlower : y.1 - M / (G : ℝ) ≤ dequant (quant y) := by
      dsimp only [dequant, quant]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hGpos]
      have h1 : (G : ℝ) * y.1 - M < ((Nat.floor ((G : ℝ) * y.1 / M) : ℕ) : ℝ) * M := by
        have := (div_lt_iff₀ hM0).mp (show (G : ℝ) * y.1 / M <
            ((Nat.floor ((G : ℝ) * y.1 / M) : ℕ) : ℝ) + 1 by linarith)
        linarith
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hloss_dist : ∀ j : Fin (N + 1),
      |regressionLoss (dqStream tQ) j - regressionLoss (liftIccStream t) j| ≤
        2 * M ^ 2 / (G : ℝ) := by
    intro j
    rcases Nat.eq_zero_or_pos t.length with ht0 | htpos
    · have hnil : t = [] := List.eq_nil_of_length_eq_zero ht0
      subst hnil
      rw [liftIccStream_nil]
      simp only [dqStream, tQ, List.map_nil, regressionLoss_nil, sub_self, abs_zero]
      positivity
    · have htQ_eq : dqStream tQ = t.map fun p ↦ (p.1, dequant (quant p.2)) := by
        simp [dqStream, tQ, List.map_map, Function.comp_def]
      have hL := abs_rangeSSE_sub_le_of_label_dist hM0.le (by positivity) t
        (fun y ↦ dequant (quant y)) hq_mem hq_dist 0 j.val
      have hR := abs_rangeSSE_sub_le_of_label_dist hM0.le (by positivity) t
        (fun y ↦ dequant (quant y)) hq_mem hq_dist j.val N
      have hcnt_sum : rangeCount (liftIccStream t) 0 j.val +
          rangeCount (liftIccStream t) j.val N = t.length := by
        have hperm := rangeLabels_perm_split (liftIccStream t) (Nat.zero_le j.val)
          (Nat.le_of_lt_succ j.isLt)
        have hp := hperm.length_eq
        rw [List.length_append, rangeLabels_length, rangeLabels_length, rangeLabels_length] at hp
        have hall : rangeCount (liftIccStream t) 0 N = (liftIccStream t).length := by
          have haux : ∀ s : List (Fin N × ℝ), rangeCount s 0 N = s.length := by
            intro s
            induction s with
            | nil => simp
            | cons p ps ih =>
              rw [rangeCount_cons, ite_eq_left ⟨Nat.zero_le _, p.1.isLt⟩, List.length_cons, ih]
              omega
          exact haux _
        rw [← hp, hall, liftIccStream_length]
      have hlen_t0 : (liftIccStream t).length = t.length := liftIccStream_length t
      have hlen_t' : (dqStream tQ).length = t.length := by simp [dqStream, tQ]
      have hm_pos : (0 : ℝ) < t.length := by exact_mod_cast htpos
      have hm1 := mul_regressionLoss_eq_sse_add_sse (hlen_t'.symm ▸ htpos) j
      have hm2 := mul_regressionLoss_eq_sse_add_sse (hlen_t0.symm ▸ htpos) j
      rw [hlen_t'] at hm1
      rw [hlen_t0] at hm2
      rw [htQ_eq] at hm1 ⊢
      have hmul_diff : (t.length : ℝ) *
          |regressionLoss (t.map fun p ↦ (p.1, dequant (quant p.2))) j -
            regressionLoss (liftIccStream t) j| ≤
          (t.length : ℝ) * (2 * M ^ 2 / (G : ℝ)) := by
        have hmul_abs : |(t.length : ℝ) *
            (regressionLoss (t.map fun p ↦ (p.1, dequant (quant p.2))) j -
              regressionLoss (liftIccStream t) j)| =
            (t.length : ℝ) *
              |regressionLoss (t.map fun p ↦ (p.1, dequant (quant p.2))) j -
                regressionLoss (liftIccStream t) j| := by
          rw [abs_mul, abs_of_pos hm_pos]
        rw [← hmul_abs, mul_sub, hm1, hm2]
        have htri : |(rangeSSE (t.map fun p ↦ (p.1, dequant (quant p.2))) 0 j.val +
            rangeSSE (t.map fun p ↦ (p.1, dequant (quant p.2))) j.val N) -
            (rangeSSE (liftIccStream t) 0 j.val + rangeSSE (liftIccStream t) j.val N)| ≤
            |rangeSSE (t.map fun p ↦ (p.1, dequant (quant p.2))) 0 j.val -
              rangeSSE (liftIccStream t) 0 j.val| +
            |rangeSSE (t.map fun p ↦ (p.1, dequant (quant p.2))) j.val N -
              rangeSSE (liftIccStream t) j.val N| := by
          have : (rangeSSE (t.map fun p ↦ (p.1, dequant (quant p.2))) 0 j.val +
              rangeSSE (t.map fun p ↦ (p.1, dequant (quant p.2))) j.val N) -
              (rangeSSE (liftIccStream t) 0 j.val + rangeSSE (liftIccStream t) j.val N) =
              (rangeSSE (t.map fun p ↦ (p.1, dequant (quant p.2))) 0 j.val -
                rangeSSE (liftIccStream t) 0 j.val) +
              (rangeSSE (t.map fun p ↦ (p.1, dequant (quant p.2))) j.val N -
                rangeSSE (liftIccStream t) j.val N) := by ring
          rw [this]; exact abs_add_le _ _
        have hcntR : (rangeCount (liftIccStream t) 0 j.val : ℝ) +
            (rangeCount (liftIccStream t) j.val N : ℝ) = (t.length : ℝ) := by
          exact_mod_cast hcnt_sum
        calc
          _ ≤ (rangeCount (liftIccStream t) 0 j.val : ℝ) * (2 * M * (M / (G : ℝ))) +
              (rangeCount (liftIccStream t) j.val N : ℝ) * (2 * M * (M / (G : ℝ))) :=
            htri.trans (add_le_add hL hR)
          _ = (t.length : ℝ) * (2 * M ^ 2 / (G : ℝ)) := by rw [← add_mul, hcntR]; ring
      exact le_of_mul_le_mul_left hmul_diff hm_pos
  have hrun : A.run t = baseAlg.run tQ := by
    simpa [A, tQ] using baseAlg.run_reduce []
      (fun p : Fin N × Set.Icc (0 : ℝ) M ↦ (p.1, quant p.2)) id t
  rw [hrun]
  have hperm : ((Finset.univ.toList).flatMap fun p : Fin N × Fin (G + 1) ↦
      List.replicate (baseAlg.state tQ p) p).Perm tQ :=
    exactHistAlg_reconstruct_perm chooseSplit tQ
  have hdq_perm : (dqStream ((Finset.univ.toList).flatMap fun p : Fin N × Fin (G + 1) ↦
      List.replicate (baseAlg.state tQ p) p)).Perm (dqStream tQ) := hperm.map _
  have hopt_j : regressionLoss (dqStream tQ) (baseAlg.run tQ) = regressionOpt (dqStream tQ) := by
    change regressionLoss (dqStream tQ) (chooseSplit _) = _
    rw [← regressionLoss_perm hdq_perm,
      Classical.choose_spec (exists_regressionOpt_split _), regressionOpt_perm hdq_perm]
  obtain ⟨jStar, hjStar⟩ := exists_regressionOpt_split (liftIccStream t)
  have h1 := (abs_le.mp (hloss_dist (baseAlg.run tQ))).1
  have h2 := (abs_le.mp (hloss_dist jStar)).2
  have h3 : regressionOpt (dqStream tQ) ≤ regressionLoss (dqStream tQ) jStar :=
    regressionOpt_le (dqStream tQ) jStar
  have h4M : 4 * M ^ 2 / (G : ℝ) ≤ ε := by norm_num [M, G, ε]
  calc regressionLoss (liftIccStream t) (baseAlg.run tQ)
      ≤ regressionLoss (dqStream tQ) (baseAlg.run tQ) + 2 * M ^ 2 / (G : ℝ) := by
        linarith only [h1]
    _ = regressionOpt (dqStream tQ) + 2 * M ^ 2 / (G : ℝ) := by rw [hopt_j]
    _ ≤ regressionLoss (dqStream tQ) jStar + 2 * M ^ 2 / (G : ℝ) := by linarith only [h3]
    _ ≤ regressionLoss (liftIccStream t) jStar + 2 * M ^ 2 / (G : ℝ) + 2 * M ^ 2 / (G : ℝ) := by
        linarith only [h2]
    _ = regressionOpt (liftIccStream t) + 4 * M ^ 2 / (G : ℝ) := by rw [hjStar]; ring
    _ ≤ regressionOpt (liftIccStream t) + ε := by linarith only [h4M]

/-- Non-vacuity witness for `lb_misclassification`: at concrete `ε = 1 / 2000 < 10⁻³`, the exact
histogram streaming algorithm satisfies ALL hypotheses of `lb_misclassification` with finite
explicit space `s`, demonstrating that the lower bound is jointly satisfiable on intended-domain
streaming algorithms. -/
theorem nonvacuity_lb_misclassification :
    let ε : ℝ := 1 / 2000
    let n : ℕ := Nat.floor (1 / (100 * ε))
    let N : ℕ := 2 * n + 1
    let m : ℕ := 9 * n ^ 2
    ∃ (σ : Type) (s : ℕ) (μ : Randomized σ (Fin N × ℤˣ) (Fin (N + 1))),
      0 < ε ∧ ε < 1 / 1000 ∧ μ.SpaceLE m s ∧
      μ.Solves (1 / 3) (fun t jHat ↦ misclassLoss t jHat ≤ misclassOpt t + ε) m := by
  intro ε n N m
  have hε0 : 0 < ε := by norm_num [ε]
  have hε : ε < 1 / 1000 := by norm_num [ε]
  let chooseSplit : List (Fin N × ℤˣ) → Fin (N + 1) := fun t ↦
    Classical.choose (exists_misclassOpt_split t)
  let A := exactHistAlg N ℤˣ chooseSplit
  refine ⟨Fin N × ℤˣ → ℕ, N * Fintype.card ℤˣ * Nat.clog 2 (m + 1), PMF.pure A,
    hε0, hε, Randomized.spaceLE_pure (exactHistAlg_spaceLE chooseSplit), ?_⟩
  refine (Randomized.solves_pure A fun t _ ↦ ?_).mono (by norm_num) le_rfl
  have hperm := exactHistAlg_reconstruct_perm chooseSplit t
  have hloss_eq : ∀ j : Fin (N + 1),
      misclassLoss ((Finset.univ.toList).flatMap fun p ↦ List.replicate (A.state t p) p) j =
        misclassLoss t j := by
    intro j
    have hpc : ∀ a b,
        posCount ((Finset.univ.toList).flatMap fun p ↦ List.replicate (A.state t p) p) a b =
          posCount t a b := by
      intro a b
      have hsub : ∀ {l₁ l₂ : List (Fin N × ℤˣ)}, l₁.Perm l₂ →
          posCount l₁ a b = posCount l₂ a b := by
        intro l₁ l₂ hp
        induction hp with
        | nil => rfl
        | cons x _ ih => rw [posCount_cons, posCount_cons, ih]
        | swap x y l => rw [posCount_cons, posCount_cons, posCount_cons, posCount_cons]; omega
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      exact hsub hperm
    have hnc : ∀ a b,
        negCount ((Finset.univ.toList).flatMap fun p ↦ List.replicate (A.state t p) p) a b =
          negCount t a b := by
      intro a b
      have hsub : ∀ {l₁ l₂ : List (Fin N × ℤˣ)}, l₁.Perm l₂ →
          negCount l₁ a b = negCount l₂ a b := by
        intro l₁ l₂ hp
        induction hp with
        | nil => rfl
        | cons x _ ih => rw [negCount_cons, negCount_cons, ih]
        | swap x y l => rw [negCount_cons, negCount_cons, negCount_cons, negCount_cons]; omega
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      exact hsub hperm
    rw [misclassLoss_eq, misclassLoss_eq, hpc 0 j.val, hpc j.val N, hnc 0 j.val, hnc j.val N,
      hperm.length_eq]
  have hopt_eq : misclassOpt ((Finset.univ.toList).flatMap fun p ↦ List.replicate (A.state t p) p) =
      misclassOpt t := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := exists_misclassOpt_split t
      rw [← hj, ← hloss_eq j]; exact misclassOpt_le _ j
    · obtain ⟨j, hj⟩ := exists_misclassOpt_split
        ((Finset.univ.toList).flatMap fun p ↦ List.replicate (A.state t p) p)
      rw [← hj, hloss_eq j]; exact misclassOpt_le _ j
  change misclassLoss t (chooseSplit _) ≤ misclassOpt t + ε
  rw [← hloss_eq, Classical.choose_spec (exists_misclassOpt_split _), hopt_eq]
  linarith

/-- Non-vacuity witness for `lb_gini` and `one_pass_gini_algorithm`: at concrete `ε = 1 / 2000`,
`tunedGiniRandom` satisfies ALL hypotheses of `lb_gini` (since `N = 2 * ⌊1 / (500 * ε)⌋ + 1 = 9`,
giving `1 / N² = 1 / 81 ≤ 1 / 3`), confirming that our upper-bound algorithm itself witnesses the
lower-bound hypotheses on non-degenerate parameters. -/
theorem nonvacuity_gini_upper_and_lower :
    let ε : ℝ := 1 / 2000
    let n : ℕ := Nat.floor (1 / (500 * ε))
    let N : ℕ := 2 * n + 1
    let m : ℕ := 201 * n ^ 2
    0 < ε ∧ ε < 1 / 1000 ∧
    (tunedGiniRandom N m ε).Solves (1 / 3)
      (fun t jHat ↦ giniLoss t jHat ≤ giniOpt t + ε) m ∧
    (tunedGiniRandom N m ε).SpaceLE m
      (regressionSplitBits N 1 (tunedReservoirSize N 1 (ε / 2))
        (tunedSketchK 1 (ε / 2)) (tunedSketchDepth N) m) := by
  intro ε n N m
  have hε0 : 0 < ε := by norm_num [ε]
  have hε : ε < 1 / 1000 := by norm_num [ε]
  have hn_eq : n = 4 := by
    have : (1 : ℝ) / (500 * ε) = 4 := by norm_num [ε]
    simp only [n, this]; norm_num
  have hN : 2 ≤ N := by omega
  obtain ⟨hsol, hsp⟩ := one_pass_gini_algorithm (N := N) (mMax := m) (m := m) hN hε0 le_rfl
  have h13 : 1 / (N : ℝ) ^ 2 ≤ 1 / 3 := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact ⟨hε0, hε, hsol.mono h13 le_rfl, hsp⟩

/-- Non-vacuity witness for `lb_regression_nat` and `tunedRegressionRandom_solves_and_space`:
at concrete `M = 2`, `ε = 1 / 500 ≤ 4 / 1000`, `tunedRegressionRandom` itself satisfies ALL
hypotheses of `lb_regression_nat` (`N = 5`, `1 / N² = 1 / 25 ≤ 1 / 3`). -/
theorem nonvacuity_regression_upper_and_lower :
    let M : ℕ := 2
    let ε : ℝ := 1 / 500
    let n : ℕ := Nat.floor (1 / (1000 * (ε / (M : ℝ) ^ 2)))
    let N : ℕ := 2 * n + 1
    let m : ℕ := 201 * n ^ 2
    1 ≤ M ∧ 0 < ε ∧ ε ≤ (M : ℝ) ^ 2 / 1000 ∧
    (tunedRegressionRandom N M m ε).Solves (1 / 3)
      (fun t jHat ↦
        regressionLoss (liftNatStream t) jHat ≤ regressionOpt (liftNatStream t) + ε) m ∧
    (tunedRegressionRandom N M m ε).SpaceLE m
      (regressionSplitBits N M (tunedReservoirSize N M ε) (tunedSketchK M ε)
        (tunedSketchDepth N) m) := by
  intro M ε n N m
  have hε0 : 0 < ε := by norm_num [ε]
  have hε : ε ≤ (M : ℝ) ^ 2 / 1000 := by norm_num [M, ε]
  have hn_eq : n = 2 := by
    have : (1 : ℝ) / (1000 * (ε / (M : ℝ) ^ 2)) = 2 := by norm_num [M, ε]
    simp only [n, this]; norm_num
  have hN : 2 ≤ N := by omega
  obtain ⟨hsol, hsp⟩ := tunedRegressionRandom_solves_and_space (N := N) (M := M) (mMax := m)
    (m := m) hN (by omega) hε0 le_rfl
  have h13 : 1 / (N : ℝ) ^ 2 ≤ 1 / 3 := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact ⟨by omega, hε0, hε, hsol.mono h13 le_rfl, hsp⟩

end Papers.arxiv_2604_20394
