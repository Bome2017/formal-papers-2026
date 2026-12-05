module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marek Gałązka and Hanna Wdowicka, "Robust and Learned Online Matching in Growing Trees",
arXiv:2609.40077 (v1), https://arxiv.org/abs/2609.40077v1. Original paper copyright (c) 2026
Marek Gałązka and Hanna Wdowicka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_40077.EpochLearning
public import Papers.arxiv_2609_40077.Learning

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# Computational Complexity, Two-Row Bellman DP, and Streaming Execution Bounds

This module formalizes the operation-count and storage complexity bounds from Gałązka and Wdowicka,
*Robust and Learned Online Matching in Growing Trees* (`arXiv:2609.40077v1`):

1. **Two-row rational Bellman DP (`O(n^2)` arithmetic ops, `O(n)` storage)**:
   `AffineForecastRat`, `mixtureForecastRat`, `dpRowStep`, `bellmanDPStage`, and
   `bellmanTwoRowDP` cast exactly to `bellmanB`, `bellmanC`, `bellmanInitValue`,
   `acceptThreshold`, and `thresholdPolicy`, using at most `3 n` stored entries and `10 n^2` ops.
2. **Executable `O(1)` streaming arrival state (`O(n)` storage)**:
   `StreamingState` and `runStreamingState` maintain `Array ℕ` degrees, `Array Bool` matched flags,
   and `matchCount` in `arrivalOps = 4` ops per arrival and `2 t ≤ 2 n` entries, matching `deg`,
   `unmatchedVerts`, and `matchCard`.
3. **Bisection and pilot-and-commit complexity**:
   `leafMeanOps` and `bisectOps` give `O(k log(1 / η))` bisection ops, `O(n^{2/3} log n)` work
   for `pilotSize n`, `O(n^2)` total ops, and `O(n)` storage for `pilotCommitTotalOps` and
   `pilotCommitStorage`.
4. **Geometric-epoch complexity**:
   `epochList` proves at most `Nat.log 2 n` (`O(log n)`) dyadic update times summing to at most
   `2 n`, giving `O(n log n)` estimation work (`epochEstOps`), `O(n^2 log n)` total ops
   (`geoUpdateTotalOps`), and `O(n)` storage (`geoUpdateStorage`).

## Source correspondence

* `\label{prop:bellman}` (Section 2): `bellmanTwoRowDP`, `bellmanDPStorage`, `bellmanTwoRowDPOps`,
  `StreamingState`, `runStreamingState`, `arrivalOps`.
* `\label{sec:learning}` (Section 6.1): `leafMeanOps`, `bisectOps`,
  `bisectOps_le_mul_one_add_log`, `bisectOps_le_mul_log`.
* `\label{thm:learning}` (Theorem 6.3): `isBigO_bisectOps_pilotSize`, `pilotCommitTotalOps`,
  `isBigO_pilotCommitTotalOps`, `pilotCommitStorage`, `isBigO_pilotCommitStorage`.
* `\label{thm:epoch}` (Theorem 7.3): `epochList`, `epochList_length_le`, `epochList_sum_le`,
  `epochEstOps`, `isBigO_epochEstOps`, `geoUpdateTotalOps`, `isBigO_geoUpdateTotalOps`,
  `geoUpdateStorage`, `isBigO_geoUpdateStorage`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_40077

/-! ### 1. Executable two-row rational Bellman DP (`O(n^2)` ops, `O(n)` storage) -/

/-- Computable rational affine attachment forecast schedule on horizon `n`. -/
structure AffineForecastRat (n : ℕ) where
  /-- Rational intercept schedule `a_t`. -/
  a : ℕ → ℚ
  /-- Rational degree-reinforcement slope schedule `β_t`. -/
  β : ℕ → ℚ

/-- Computable rational affine degree attachment kernel `q_t(d) = a_t + β_t d`. -/
def AffineForecastRat.kernel {n : ℕ} (Q : AffineForecastRat n) (t d : ℕ) : ℚ :=
  Q.a t + Q.β t * (d : ℚ)

/-- Definitional expansion of `AffineForecastRat.kernel`. -/
theorem AffineForecastRat.kernel_def {n : ℕ} (Q : AffineForecastRat n) (t d : ℕ) :
    Q.kernel t d = Q.a t + Q.β t * (d : ℚ) := by
  unfold AffineForecastRat.kernel; rfl

/-- Predicate that `Qr : AffineForecastRat n` casts to `Q : AffineForecast n` for `2 ≤ t < n`. -/
def AffineForecastRat.CastsTo {n : ℕ} (Qr : AffineForecastRat n) (Q : AffineForecast n) : Prop :=
  (∀ t, 2 ≤ t → t < n → (Qr.a t : ℝ) = Q.a t) ∧
    (∀ t, 2 ≤ t → t < n → (Qr.β t : ℝ) = Q.β t)

/-- Definitional expansion of `AffineForecastRat.CastsTo`. -/
theorem AffineForecastRat.castsTo_def {n : ℕ} (Qr : AffineForecastRat n) (Q : AffineForecast n) :
    Qr.CastsTo Q ↔
      (∀ t, 2 ≤ t → t < n → (Qr.a t : ℝ) = Q.a t) ∧
        (∀ t, 2 ≤ t → t < n → (Qr.β t : ℝ) = Q.β t) := by
  unfold AffineForecastRat.CastsTo; rfl

/-- Kernel cast bridge for `AffineForecastRat.CastsTo`. -/
theorem AffineForecastRat.castsTo_kernel {n : ℕ} {Qr : AffineForecastRat n} {Q : AffineForecast n}
    (hCast : Qr.CastsTo Q) {t : ℕ} (ht2 : 2 ≤ t) (htn : t < n) (d : ℕ) :
    (Qr.kernel t d : ℝ) = Q.kernel t d := by
  rw [AffineForecastRat.castsTo_def] at hCast
  rw [AffineForecastRat.kernel_def, AffineForecast.kernel_def]
  push_cast; rw [hCast.1 t ht2 htn, hCast.2 t ht2 htn]

/-- Computable rational uniform--preferential mixture forecast with parameter `θ : ℚ`. -/
def mixtureForecastRat (n : ℕ) (θ : ℚ) : AffineForecastRat n where
  a t := (1 - θ) / (t : ℚ)
  β t := θ / (2 * ((t : ℚ) - 1))

/-- Intercept formula for `mixtureForecastRat`. -/
@[simp] theorem mixtureForecastRat_a (n : ℕ) (θ : ℚ) (t : ℕ) :
    (mixtureForecastRat n θ).a t = (1 - θ) / (t : ℚ) := by
  unfold mixtureForecastRat; rfl

/-- Slope formula for `mixtureForecastRat`. -/
@[simp] theorem mixtureForecastRat_β (n : ℕ) (θ : ℚ) (t : ℕ) :
    (mixtureForecastRat n θ).β t = θ / (2 * ((t : ℚ) - 1)) := by
  unfold mixtureForecastRat; rfl

/-- Kernel formula for `mixtureForecastRat`. -/
theorem mixtureForecastRat_kernel (n : ℕ) (θ : ℚ) (t d : ℕ) :
    (mixtureForecastRat n θ).kernel t d =
      (1 - θ) / (t : ℚ) + θ * (d : ℚ) / (2 * ((t : ℚ) - 1)) := by
  rw [AffineForecastRat.kernel_def, mixtureForecastRat_a, mixtureForecastRat_β, div_mul_eq_mul_div]

/-- Exact `ℚ → ℝ` cast bridge between `mixtureForecastRat` and `mixtureForecast`. -/
theorem mixtureForecastRat_kernel_cast (n : ℕ) (θ : ℚ) (hθ0 : 0 ≤ (θ : ℝ))
    (hθ1 : (θ : ℝ) ≤ 1) (t d : ℕ) :
    ((mixtureForecastRat n θ).kernel t d : ℝ) =
      (mixtureForecast n (θ : ℝ) hθ0 hθ1).kernel t d := by
  rw [mixtureForecastRat_kernel, mixtureForecast_kernel]; push_cast; rfl

/-- Cast compatibility `CastsTo` between `mixtureForecastRat` and `mixtureForecast`. -/
theorem mixtureForecastRat_castsTo (n : ℕ) (θ : ℚ) (hθ0 : 0 ≤ (θ : ℝ)) (hθ1 : (θ : ℝ) ≤ 1) :
    (mixtureForecastRat n θ).CastsTo (mixtureForecast n (θ : ℝ) hθ0 hθ1) := by
  rw [AffineForecastRat.castsTo_def]
  exact ⟨fun t _ _ ↦ by rw [mixtureForecastRat_a, mixtureForecast_a]; push_cast; rfl,
    fun t _ _ ↦ by rw [mixtureForecastRat_β, mixtureForecast_β]; push_cast; rfl⟩

/-- State/result of the two-row rational Bellman DP, storing only `curRow`, `nextRow`,
`thresholds`, `cVal`, and the arithmetic operation count `ops`. -/
structure BellmanDPResult where
  /-- Current Bellman vertex-price row `[b_s(1), ..., b_s(s - 1)]`. -/
  curRow : List ℚ
  /-- Next-time Bellman vertex-price row `[b_{s+1}(1), ..., b_{s+1}(s)]`. -/
  nextRow : List ℚ
  /-- Stored degree acceptance thresholds `[τ_s, ..., τ_{n - 1}]`. -/
  thresholds : List ℕ
  /-- Base constant `c_s`. -/
  cVal : ℚ
  /-- Cumulative arithmetic and comparison operations performed. -/
  ops : ℕ
  deriving DecidableEq

/-- Total number of stored list entries (`curRow`, `nextRow`, `thresholds`) in a DP result. -/
def dpResultStorage (res : BellmanDPResult) : ℕ :=
  res.curRow.length + res.nextRow.length + res.thresholds.length

/-- Definitional expansion of `dpResultStorage`. -/
theorem dpResultStorage_def (res : BellmanDPResult) :
    dpResultStorage res = res.curRow.length + res.nextRow.length + res.thresholds.length := by
  unfold dpResultStorage; rfl

/-- One backward Bellman row step at time `s`, returning `(curRow, tau_s, ops)` solely from
`nextRow`. -/
def dpRowStep {n : ℕ} (Qr : AffineForecastRat n) (s : ℕ) (nextRow : List ℚ) :
    List ℚ × ℕ × ℕ :=
  let b1 := nextRow.getD 0 0
  let curRow := (List.range (s - 1)).map fun i ↦
    let q := Qr.kernel s (i + 1)
    (1 - q) * nextRow.getD i 0 + q * max (nextRow.getD (i + 1) 0) (1 - b1)
  let tau := (List.range (s - 1)).countP fun i ↦ decide (nextRow.getD (i + 1) 0 + b1 ≤ 1)
  (curRow, tau, 10 * (s - 1))

/-- Definitional expansion of `dpRowStep`. -/
theorem dpRowStep_def {n : ℕ} (Qr : AffineForecastRat n) (s : ℕ) (nextRow : List ℚ) :
    dpRowStep Qr s nextRow =
      ((List.range (s - 1)).map (fun i ↦
        let q := Qr.kernel s (i + 1)
        (1 - q) * nextRow.getD i 0 + q * max (nextRow.getD (i + 1) 0) (1 - nextRow.getD 0 0)),
       (List.range (s - 1)).countP (fun i ↦
        decide (nextRow.getD (i + 1) 0 + nextRow.getD 0 0 ≤ 1)),
       10 * (s - 1)) := by
  unfold dpRowStep; rfl

/-- Row length produced by `dpRowStep`. -/
@[simp] theorem dpRowStep_length {n : ℕ} (Qr : AffineForecastRat n) (s : ℕ) (nextRow : List ℚ) :
    (dpRowStep Qr s nextRow).1.length = s - 1 := by
  rw [dpRowStep_def]; simp

/-- Operation count charged by `dpRowStep`. -/
@[simp] theorem dpRowStep_ops {n : ℕ} (Qr : AffineForecastRat n) (s : ℕ) (nextRow : List ℚ) :
    (dpRowStep Qr s nextRow).2.2 = 10 * (s - 1) := by
  rw [dpRowStep_def]

/-- Intermediate stage `s` of the backward two-row rational Bellman DP on horizon `n`. -/
def bellmanDPStage {n : ℕ} (Qr : AffineForecastRat n) : ℕ → BellmanDPResult
  | s =>
    if _hs : s < n then
      let prev := bellmanDPStage Qr (s + 1)
      let step := dpRowStep Qr s prev.curRow
      { curRow := step.1
        nextRow := prev.curRow
        thresholds := step.2.1 :: prev.thresholds
        cVal := prev.cVal + prev.curRow.getD 0 0
        ops := prev.ops + step.2.2 + 1 }
    else
      { curRow := List.replicate (n - 1) 0, nextRow := [], thresholds := [], cVal := 0, ops := 0 }
termination_by s => n - s

/-- Base-stage identity for `bellmanDPStage` when `n ≤ s`. -/
@[simp] theorem bellmanDPStage_of_le {n : ℕ} (Qr : AffineForecastRat n) {s : ℕ} (hns : n ≤ s) :
    bellmanDPStage Qr s =
      { curRow := List.replicate (n - 1) 0
        nextRow := [], thresholds := [], cVal := 0, ops := 0 } := by
  rw [bellmanDPStage, dite_eq_right_iff.mpr (fun h ↦ (not_lt_of_ge hns h).elim)]

/-- Step equation for `bellmanDPStage` when `s < n`. -/
theorem bellmanDPStage_of_lt {n : ℕ} (Qr : AffineForecastRat n) {s : ℕ} (hsn : s < n) :
    bellmanDPStage Qr s =
      let prev := bellmanDPStage Qr (s + 1)
      let step := dpRowStep Qr s prev.curRow
      { curRow := step.1
        nextRow := prev.curRow
        thresholds := step.2.1 :: prev.thresholds
        cVal := prev.cVal + prev.curRow.getD 0 0
        ops := prev.ops + step.2.2 + 1 } := by
  conv_lhs => rw [bellmanDPStage]
  exact dite_eq_left_iff.mpr (fun h ↦ (h hsn).elim)

/-- Full execution of the two-row rational Bellman DP down to time `t = 2`. -/
def bellmanTwoRowDP {n : ℕ} (Qr : AffineForecastRat n) : BellmanDPResult :=
  if 2 ≤ n then bellmanDPStage Qr 2
  else { curRow := [], nextRow := [], thresholds := [], cVal := 0, ops := 0 }

/-- Definitional expansion of `bellmanTwoRowDP`. -/
theorem bellmanTwoRowDP_def {n : ℕ} (Qr : AffineForecastRat n) :
    bellmanTwoRowDP Qr =
      if 2 ≤ n then bellmanDPStage Qr 2
      else { curRow := [], nextRow := [], thresholds := [], cVal := 0, ops := 0 } := by
  unfold bellmanTwoRowDP; rfl

/-- Peak stored entry count of `bellmanTwoRowDP` on horizon `n`. -/
def bellmanDPStorage (n : ℕ) : ℕ :=
  if 2 ≤ n then
    (Finset.Ico 2 (n + 1)).sup (fun s ↦ (s - 1) + (if s = n then 0 else s) + (n - s))
  else 0

/-- Definitional expansion of `bellmanDPStorage`. -/
theorem bellmanDPStorage_def (n : ℕ) :
    bellmanDPStorage n =
      if 2 ≤ n then
        (Finset.Ico 2 (n + 1)).sup (fun s ↦ (s - 1) + (if s = n then 0 else s) + (n - s))
      else 0 := by
  unfold bellmanDPStorage; rfl

/-- Exact arithmetic and comparison operation count of `bellmanTwoRowDP` on horizon `n`. -/
def bellmanTwoRowDPOps (n : ℕ) : ℕ :=
  ∑ s ∈ Finset.Ico 2 n, (10 * (s - 1) + 1)

/-- Definitional expansion of `bellmanTwoRowDPOps`. -/
theorem bellmanTwoRowDPOps_def (n : ℕ) :
    bellmanTwoRowDPOps n = ∑ s ∈ Finset.Ico 2 n, (10 * (s - 1) + 1) := by
  unfold bellmanTwoRowDPOps; rfl

/-- Exact row and threshold lengths at every stage `2 ≤ s ≤ n`, plus peak storage bound. -/
theorem bellmanDPStage_lengths {n : ℕ} (Qr : AffineForecastRat n) {s : ℕ}
    (hs2 : 2 ≤ s) (hsn : s ≤ n) :
    (bellmanDPStage Qr s).curRow.length = s - 1 ∧
      (bellmanDPStage Qr s).nextRow.length = (if s = n then 0 else s) ∧
      (bellmanDPStage Qr s).thresholds.length = n - s ∧
      dpResultStorage (bellmanDPStage Qr s) ≤ bellmanDPStorage n := by
  have hstor : bellmanDPStorage n =
      (Finset.Ico 2 (n + 1)).sup (fun t ↦ (t - 1) + (if t = n then 0 else t) + (n - t)) := by
    rw [bellmanDPStorage_def, ite_eq_left_iff.mpr (fun h ↦ (h (by omega : 2 ≤ n)).elim)]
  rcases eq_or_lt_of_le hsn with rfl | hlt
  · rw [bellmanDPStage_of_le Qr le_rfl]
    refine ⟨by simp, by simp, by simp, ?_⟩
    rw [dpResultStorage_def, hstor]
    simp only [List.length_replicate, List.length_nil, add_zero]
    have hsup := Finset.le_sup
      (f := fun t ↦ (t - 1) + (if t = s then 0 else t) + (s - t))
      (Finset.mem_Ico.mpr ⟨hs2, Nat.lt_add_one s⟩)
    simpa using hsup
  · have ih := bellmanDPStage_lengths Qr (by omega : 2 ≤ s + 1) (by omega : s + 1 ≤ n)
    rw [bellmanDPStage_of_lt Qr hlt]
    dsimp only
    have hne : s ≠ n := Nat.ne_of_lt hlt
    have hcur : (dpRowStep Qr s (bellmanDPStage Qr (s + 1)).curRow).1.length = s - 1 :=
      dpRowStep_length Qr s _
    have hnext : (bellmanDPStage Qr (s + 1)).curRow.length = if s = n then 0 else s := by
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), ih.1]; omega
    have hthr : ((dpRowStep Qr s (bellmanDPStage Qr (s + 1)).curRow).2.1 ::
        (bellmanDPStage Qr (s + 1)).thresholds).length = n - s := by
      rw [List.length_cons, ih.2.2.1]; omega
    refine ⟨hcur, hnext, hthr, ?_⟩
    rw [dpResultStorage_def, hcur, hnext, hthr, hstor]
    exact Finset.le_sup (f := fun t ↦ (t - 1) + (if t = n then 0 else t) + (n - t))
      (Finset.mem_Ico.mpr ⟨hs2, Nat.lt_add_one_iff.mpr hsn⟩)
termination_by n - s

/-- Componentwise `≤ n` length bounds and `dpResultStorage` bound for `bellmanTwoRowDP Qr`. -/
theorem bellmanTwoRowDP_storage_bounds {n : ℕ} (Qr : AffineForecastRat n) :
    (bellmanTwoRowDP Qr).curRow.length ≤ n ∧
      (bellmanTwoRowDP Qr).nextRow.length ≤ n ∧
      (bellmanTwoRowDP Qr).thresholds.length ≤ n ∧
      dpResultStorage (bellmanTwoRowDP Qr) ≤ bellmanDPStorage n := by
  rw [bellmanTwoRowDP_def]
  by_cases hn2 : 2 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hn2).elim)]
    have hlen := bellmanDPStage_lengths Qr le_rfl hn2
    refine ⟨by omega, ?_, by omega, hlen.2.2.2⟩
    rw [hlen.2.1]; split_ifs <;> omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hn2 h).elim), dpResultStorage_def, bellmanDPStorage_def,
      ite_eq_right_iff.mpr (fun h ↦ (hn2 h).elim)]
    simp

/-- Peak two-row + threshold storage satisfies `bellmanDPStorage n ≤ 3 * n`. -/
theorem bellmanDPStorage_le (n : ℕ) : bellmanDPStorage n ≤ 3 * n := by
  rw [bellmanDPStorage_def]
  split_ifs with hn2
  · refine Finset.sup_le (fun s hs ↦ ?_)
    have hs_mem := Finset.mem_Ico.mp hs
    have h2 : (if s = n then 0 else s) ≤ n := by split_ifs <;> omega
    omega
  · omega

/-- Asymptotic `O(n)` storage bound for `bellmanDPStorage`. -/
theorem isBigO_bellmanDPStorage :
    (fun n : ℕ ↦ (bellmanDPStorage n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 3 (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast bellmanDPStorage_le n

/-- Exact arithmetic operation count at stage `s ≤ n` of `bellmanDPStage`. -/
theorem bellmanDPStage_ops {n : ℕ} (Qr : AffineForecastRat n) {s : ℕ} (hsn : s ≤ n) :
    (bellmanDPStage Qr s).ops = ∑ t ∈ Finset.Ico s n, (10 * (t - 1) + 1) := by
  rcases eq_or_lt_of_le hsn with rfl | hlt
  · rw [bellmanDPStage_of_le Qr le_rfl, Finset.Ico_self, Finset.sum_empty]
  · rw [bellmanDPStage_of_lt Qr hlt]
    dsimp only
    rw [dpRowStep_ops, bellmanDPStage_ops Qr (by omega : s + 1 ≤ n)]
    have hIco : Finset.Ico s n = insert s (Finset.Ico (s + 1) n) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    omega
termination_by n - s

/-- Operation count `(bellmanTwoRowDP Qr).ops` equals `bellmanTwoRowDPOps n`. -/
theorem bellmanTwoRowDP_ops {n : ℕ} (Qr : AffineForecastRat n) :
    (bellmanTwoRowDP Qr).ops = bellmanTwoRowDPOps n := by
  rw [bellmanTwoRowDP_def, bellmanTwoRowDPOps_def]
  by_cases hn2 : 2 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hn2).elim), bellmanDPStage_ops Qr hn2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hn2 h).elim),
      Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]

/-- Quadratic arithmetic operation bound `bellmanTwoRowDPOps n ≤ 10 * n ^ 2`. -/
theorem bellmanTwoRowDPOps_le (n : ℕ) : bellmanTwoRowDPOps n ≤ 10 * n ^ 2 := by
  rw [bellmanTwoRowDPOps_def]
  calc
    ∑ s ∈ Finset.Ico 2 n, (10 * (s - 1) + 1)
      ≤ ∑ _s ∈ Finset.Ico 2 n, (10 * n) :=
        Finset.sum_le_sum (fun s hs ↦ by have := (Finset.mem_Ico.mp hs).2; omega)
    _ = (n - 2) * (10 * n) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    _ ≤ n * (10 * n) := Nat.mul_le_mul_right _ (Nat.sub_le n 2)
    _ = 10 * n ^ 2 := by ring

/-- Asymptotic `O(n^2)` arithmetic operation bound for `bellmanTwoRowDPOps`. -/
theorem isBigO_bellmanTwoRowDPOps :
    (fun n : ℕ ↦ (bellmanTwoRowDPOps n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 10 (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact_mod_cast bellmanTwoRowDPOps_le n

private lemma countP_range_eq_card_filter_Ico (s : ℕ) (p : ℕ → Bool) (q : ℕ → Prop)
    [DecidablePred q] (hpq : ∀ i, i < s - 1 → (p i = true ↔ q (i + 1))) :
    (List.range (s - 1)).countP p = ((Finset.Ico 1 s).filter q).card := by
  rw [List.countP_eq_length_filter]
  have h1 :
      ((List.range (s - 1)).filter p).length =
        ((Finset.range (s - 1)).filter (fun i ↦ p i = true)).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter p)]
    congr 1; ext i; simp
  rw [h1]
  refine Finset.card_bij (fun i _ ↦ i + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, (hpq i hi.1).mp hi.2⟩
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Ico] at hd
    refine ⟨d - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    exact (hpq (d - 1) (by omega)).mpr (by convert hd.2 using 2; omega)

/-- Exact semantic correctness at every stage `2 ≤ s ≤ n` of `bellmanDPStage`: when `Qr` casts
to `Q`, `curRow` stores `bellmanB Q s`, `cVal` casts to `bellmanC Q s`, and `thresholds` stores
`acceptThreshold Q`. -/
theorem bellmanDPStage_correct {n : ℕ} {Qr : AffineForecastRat n} {Q : AffineForecast n}
    (hCast : Qr.CastsTo Q) {s : ℕ} (hs2 : 2 ≤ s) (hsn : s ≤ n) :
    (∀ d, 1 ≤ d → d < s →
      ∃ hlt : d - 1 < (bellmanDPStage Qr s).curRow.length,
        ((bellmanDPStage Qr s).curRow[d - 1]'hlt : ℝ) = bellmanB Q s d) ∧
    ((bellmanDPStage Qr s).cVal : ℝ) = bellmanC Q s ∧
    (∀ t, s ≤ t → t < n →
      ∃ hlt : t - s < (bellmanDPStage Qr s).thresholds.length,
        (bellmanDPStage Qr s).thresholds[t - s]'hlt = acceptThreshold Q t) := by
  rcases eq_or_lt_of_le hsn with rfl | hlt
  · rw [bellmanDPStage_of_le Qr le_rfl]
    refine ⟨fun d hd1 hds ↦ ⟨by simp; omega, by simp [bellmanB_of_le]⟩,
      by simp [bellmanC_of_le], fun t hst hts ↦ (Nat.not_lt_of_ge hst hts).elim⟩
  · have ih := bellmanDPStage_correct hCast (by omega : 2 ≤ s + 1) (by omega : s + 1 ≤ n)
    have ih_len := bellmanDPStage_lengths Qr (by omega : 2 ≤ s + 1) (by omega : s + 1 ≤ n)
    have getD_prev : ∀ j, 1 ≤ j → j < s + 1 →
        ((bellmanDPStage Qr (s + 1)).curRow.getD (j - 1) 0 : ℝ) = bellmanB Q (s + 1) j := by
      intro j hj1 hjs
      obtain ⟨hltj, hvalj⟩ := ih.1 j hj1 hjs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltj, Option.getD_some, hvalj]
    rw [bellmanDPStage_of_lt Qr hlt]
    dsimp only
    have htau_eq :
        (dpRowStep Qr s (bellmanDPStage Qr (s + 1)).curRow).2.1 = acceptThreshold Q s := by
      classical
      rw [dpRowStep_def, acceptThreshold_def]
      refine countP_range_eq_card_filter_Ico s _ _ (fun i _ ↦ ?_)
      rw [decide_eq_true_eq]
      have h1 : ((bellmanDPStage Qr (s + 1)).curRow.getD (i + 1) 0 : ℝ) =
          bellmanB Q (s + 1) (i + 2) := by simpa using getD_prev (i + 2) (by omega) (by omega)
      have h0 : ((bellmanDPStage Qr (s + 1)).curRow.getD 0 0 : ℝ) =
          bellmanB Q (s + 1) 1 := by simpa using getD_prev 1 le_rfl (by omega)
      have hq := (Rat.cast_le (K := ℝ)
        (p := (bellmanDPStage Qr (s + 1)).curRow.getD (i + 1) 0 +
          (bellmanDPStage Qr (s + 1)).curRow.getD 0 0) (q := 1)).symm
      push_cast at hq
      rw [hq, h1, h0]
    refine ⟨?_, ?_, ?_⟩
    · intro d hd1 hds
      refine ⟨by rw [dpRowStep_length]; omega, ?_⟩
      simp only [dpRowStep_def, List.getElem_map, List.getElem_range]
      rw [show d - 1 + 1 = d by omega]
      push_cast
      have hd_prev : ((bellmanDPStage Qr (s + 1)).curRow.getD (d - 1) 0 : ℝ) =
          bellmanB Q (s + 1) d := getD_prev d hd1 (Nat.lt_succ_of_lt hds)
      have hd1_prev : ((bellmanDPStage Qr (s + 1)).curRow.getD d 0 : ℝ) =
          bellmanB Q (s + 1) (d + 1) := by
        simpa using getD_prev (d + 1) (by omega) (Nat.succ_lt_succ hds)
      have h0_prev : ((bellmanDPStage Qr (s + 1)).curRow.getD 0 0 : ℝ) =
          bellmanB Q (s + 1) 1 := by
        simpa using getD_prev 1 le_rfl (by omega)
      rw [AffineForecastRat.castsTo_kernel hCast hs2 hlt d, hd_prev, hd1_prev, h0_prev,
        bellmanB_of_lt Q hlt d]
    · push_cast
      rw [ih.2.1, show (0 : ℕ) = 1 - 1 from rfl, getD_prev 1 le_rfl (by omega),
        bellmanC_of_lt Q hlt]
    · intro t hst htn
      refine ⟨by rw [List.length_cons, ih_len.2.2.1]; omega, ?_⟩
      rcases eq_or_lt_of_le hst with rfl | hst'
      · simp [htau_eq]
      · have hsub : t - s = (t - (s + 1)) + 1 := by omega
        simp_rw [hsub, List.getElem_cons_succ]
        exact (ih.2.2 t (by omega : s + 1 ≤ t) htn).2
termination_by n - s

/-- Exact cast agreement of `curRow[0]` and `cVal` in `bellmanTwoRowDP Qr` with `bellmanB Q 2 1`,
`bellmanC Q 2`, and `bellmanInitValue Q` for `2 ≤ n`. -/
theorem bellmanTwoRowDP_init_correct {n : ℕ} (hn2 : 2 ≤ n) {Qr : AffineForecastRat n}
    {Q : AffineForecast n} (hCast : Qr.CastsTo Q) :
    ((bellmanTwoRowDP Qr).curRow.getD 0 0 : ℝ) = bellmanB Q 2 1 ∧
      ((bellmanTwoRowDP Qr).cVal : ℝ) = bellmanC Q 2 ∧
      ((bellmanTwoRowDP Qr).cVal : ℝ) +
        max 1 (2 * ((bellmanTwoRowDP Qr).curRow.getD 0 0 : ℝ)) = bellmanInitValue Q := by
  rw [bellmanTwoRowDP_def, ite_eq_left_iff.mpr (fun h ↦ (h hn2).elim)]
  have hcorr := bellmanDPStage_correct hCast le_rfl hn2
  obtain ⟨hlt, hval⟩ := hcorr.1 1 le_rfl (by omega)
  have h0 : ((bellmanDPStage Qr 2).curRow.getD 0 0 : ℝ) = bellmanB Q 2 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simpa using hval
  refine ⟨h0, hcorr.2.1, ?_⟩
  rw [h0, hcorr.2.1, bellmanInitValue_def]

/-- Exact equality between stored thresholds of `bellmanTwoRowDP Qr` and `acceptThreshold Q`. -/
theorem bellmanTwoRowDP_threshold_eq {n : ℕ} {Qr : AffineForecastRat n} {Q : AffineForecast n}
    (hCast : Qr.CastsTo Q) {s : ℕ} (hs2 : 2 ≤ s) (hsn : s < n) :
    ∃ hlt : s - 2 < (bellmanTwoRowDP Qr).thresholds.length,
      (bellmanTwoRowDP Qr).thresholds[s - 2]'hlt = acceptThreshold Q s := by
  have hn2 : 2 ≤ n := by omega
  rw [bellmanTwoRowDP_def, ite_eq_left_iff.mpr (fun h ↦ (h hn2).elim)]
  exact (bellmanDPStage_correct hCast le_rfl hn2).2.2 s hs2 hsn

/-- Exact agreement between `thresholdPolicy Q` and the stored threshold in `bellmanTwoRowDP Qr`
at every arrival step `2 ≤ s < n`. -/
theorem thresholdPolicy_acceptProb_eq_bellmanTwoRowDP {n : ℕ} {Qr : AffineForecastRat n}
    {Q : AffineForecast n} (hCast : Qr.CastsTo Q) {s : ℕ} (hs2 : 2 ≤ s) (hsn : s < n)
    (h : TreeHistory s) (U : Finset (Fin s)) (v : Fin s) :
    (thresholdPolicy Q).acceptProb s h U v =
      if deg h v ≤ (bellmanTwoRowDP Qr).thresholds.getD (s - 2) 0 then 1 else 0 := by
  obtain ⟨hlt, htau⟩ := bellmanTwoRowDP_threshold_eq hCast hs2 hsn
  have hget : (bellmanTwoRowDP Qr).thresholds.getD (s - 2) 0 = acceptThreshold Q s := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, htau]
  rw [hget]
  exact thresholdPolicy_acceptProb_eq_ite_le_acceptThreshold Q hs2 hsn h U v

/-- Exact agreement between `(thresholdPolicy Q).seedProb` and the seed condition on
`bellmanTwoRowDP Qr`. -/
theorem thresholdPolicy_seedProb_eq_bellmanTwoRowDP {n : ℕ} (hn2 : 2 ≤ n)
    {Qr : AffineForecastRat n} {Q : AffineForecast n} (hCast : Qr.CastsTo Q) :
    (thresholdPolicy Q).seedProb =
      if 2 * (bellmanTwoRowDP Qr).curRow.getD 0 0 ≤ 1 then 1 else 0 := by
  have hinit := (bellmanTwoRowDP_init_correct hn2 hCast).1
  rw [thresholdPolicy_seedProb]
  have hq := (Rat.cast_le (K := ℝ)
    (p := 2 * (bellmanTwoRowDP Qr).curRow.getD 0 0) (q := 1)).symm
  push_cast at hq; rw [hinit] at hq
  exact ite_congr (propext hq.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-! ### 2. Executable `O(1)` streaming arrival state (`O(n)` storage) -/

/-- Constant-time streaming state maintained across tree arrivals. -/
structure StreamingState where
  /-- Current vertex degrees indexed by arrival time `0, ..., t - 1`. -/
  degrees : Array ℕ
  /-- Current vertex matched flags (`true` iff already matched). -/
  matched : Array Bool
  /-- Number of matched edges accepted so far. -/
  matchCount : ℕ
  deriving DecidableEq

/-- Constant operation count per arrival in `stepStreamingState` (`4` constant-time updates). -/
def arrivalOps : ℕ := 4

/-- Definitional expansion of `arrivalOps`. -/
theorem arrivalOps_def : arrivalOps = 4 := by unfold arrivalOps; rfl

/-- Constant `O(1)` per-arrival operation bound. -/
theorem isBigO_arrivalOps :
    (fun _ : ℕ ↦ (arrivalOps : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 4 (Filter.eventually_atTop.mpr ⟨0, fun _ _ ↦ ?_⟩)
  rw [arrivalOps_def]; norm_num

/-- Number of array entries stored in a `StreamingState`. -/
def streamingStorage (st : StreamingState) : ℕ :=
  st.degrees.size + st.matched.size

/-- Definitional expansion of `streamingStorage`. -/
theorem streamingStorage_def (st : StreamingState) :
    streamingStorage st = st.degrees.size + st.matched.size := by
  unfold streamingStorage; rfl

/-- Deterministic online policy induced by seed decision `seedDec` and threshold schedule `τ`. -/
def thresholdDetPolicy (seedDec : Bool) (τ : ℕ → ℕ) : DetOnlinePolicy where
  seedDec := seedDec
  acceptDec s h _ v := decide (deg h v ≤ τ s)

/-- Seed decision of `thresholdDetPolicy`. -/
@[simp] theorem thresholdDetPolicy_seedDec (seedDec : Bool) (τ : ℕ → ℕ) :
    (thresholdDetPolicy seedDec τ).seedDec = seedDec := by
  unfold thresholdDetPolicy; rfl

/-- Acceptance decision of `thresholdDetPolicy`. -/
@[simp] theorem thresholdDetPolicy_acceptDec (seedDec : Bool) (τ : ℕ → ℕ) (s : ℕ)
    (h : TreeHistory s) (U : Finset (Fin s)) (v : Fin s) :
    (thresholdDetPolicy seedDec τ).acceptDec s h U v = decide (deg h v ≤ τ s) := by
  unfold thresholdDetPolicy; rfl

/-- Equivalence between `thresholdDetPolicy` and `thresholdPolicy Q` on `2 ≤ s < n`. -/
theorem thresholdDetPolicy_toOnlinePolicy_eq_thresholdPolicy {n : ℕ} {Q : AffineForecast n}
    (seedDec : Bool) (hseed : seedDec = true ↔ 2 * bellmanB Q 2 1 ≤ 1)
    (τ : ℕ → ℕ) (hτ : ∀ s, 2 ≤ s → s < n → τ s = acceptThreshold Q s) :
    (thresholdDetPolicy seedDec τ).toOnlinePolicy.seedProb = (thresholdPolicy Q).seedProb ∧
      ∀ {s : ℕ}, 2 ≤ s → s < n → ∀ (h : TreeHistory s) (U : Finset (Fin s)) (v : Fin s),
        (thresholdDetPolicy seedDec τ).toOnlinePolicy.acceptProb s h U v =
          (thresholdPolicy Q).acceptProb s h U v := by
  constructor
  · rw [DetOnlinePolicy.toOnlinePolicy_seedProb, thresholdDetPolicy_seedDec,
      thresholdPolicy_seedProb]
    exact ite_congr (propext hseed) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · intro s hs2 hsn h U v
    rw [DetOnlinePolicy.toOnlinePolicy_acceptProb, thresholdDetPolicy_acceptDec,
      thresholdPolicy_acceptProb_eq_ite_le_acceptThreshold Q hs2 hsn h U v, hτ s hs2 hsn]
    simp

/-- Initial two-vertex streaming state at time `t = 2` given seed-edge decision `seedDec`. -/
def initStreamingState (seedDec : Bool) : StreamingState where
  degrees := #[1, 1]
  matched := #[seedDec, seedDec]
  matchCount := if seedDec then 1 else 0

/-- Definitional expansion of `initStreamingState`. -/
theorem initStreamingState_def (seedDec : Bool) :
    initStreamingState seedDec =
      { degrees := #[1, 1], matched := #[seedDec, seedDec],
        matchCount := if seedDec then 1 else 0 } := by
  unfold initStreamingState; rfl

/-- Constant-time `O(1)` streaming arrival update given threshold `tau` and parent index `p`. -/
def stepStreamingState (tau : ℕ) (st : StreamingState) (p : ℕ) : StreamingState :=
  let d := st.degrees.getD p 0
  let acc := !st.matched.getD p false && decide (d ≤ tau)
  { degrees := (st.degrees.setIfInBounds p (d + 1)).push 1
    matched := if acc then (st.matched.setIfInBounds p true).push true else st.matched.push false
    matchCount := if acc then st.matchCount + 1 else st.matchCount }

/-- Definitional expansion of `stepStreamingState`. -/
theorem stepStreamingState_def (tau : ℕ) (st : StreamingState) (p : ℕ) :
    stepStreamingState tau st p =
      let d := st.degrees.getD p 0
      let acc := !st.matched.getD p false && decide (d ≤ tau)
      { degrees := (st.degrees.setIfInBounds p (d + 1)).push 1
        matched := if acc then (st.matched.setIfInBounds p true).push true
                   else st.matched.push false
        matchCount := if acc then st.matchCount + 1 else st.matchCount } := by
  unfold stepStreamingState; rfl

/-- Array size update identities for `stepStreamingState`. -/
theorem stepStreamingState_size (tau : ℕ) (st : StreamingState) (p : ℕ) :
    (stepStreamingState tau st p).degrees.size = st.degrees.size + 1 ∧
      (stepStreamingState tau st p).matched.size = st.matched.size + 1 := by
  rw [stepStreamingState_def]
  constructor
  · simp
  · dsimp only; split_ifs <;> simp

/-- Sequential execution of `stepStreamingState` along a tree history `h : TreeHistory t`. -/
def runStreamingState (seedDec : Bool) (τ : ℕ → ℕ) : ∀ {t : ℕ}, TreeHistory t → StreamingState
  | 0, _ => { degrees := #[], matched := #[], matchCount := 0 }
  | 1, _ => { degrees := #[0], matched := #[false], matchCount := 0 }
  | 2, _ => initStreamingState seedDec
  | s + 3, (h, p) => stepStreamingState (τ (s + 2)) (runStreamingState seedDec τ h) p.val

/-- Initial state identity for `runStreamingState`. -/
theorem runStreamingState_init (seedDec : Bool) (τ : ℕ → ℕ) :
    runStreamingState seedDec τ initHistory = initStreamingState seedDec := by
  unfold runStreamingState; rfl

/-- Two-vertex state identity for `runStreamingState`. -/
@[simp] theorem runStreamingState_two (seedDec : Bool) (τ : ℕ → ℕ) (h : TreeHistory 2) :
    runStreamingState seedDec τ h = initStreamingState seedDec := by
  rw [treeHistory_two_eq_initHistory h, runStreamingState_init]

/-- One-step extension equation for `runStreamingState` on `t ≥ 2`. -/
@[simp] theorem runStreamingState_extendHistory (seedDec : Bool) (τ : ℕ → ℕ) {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) (p : Fin t) :
    runStreamingState seedDec τ (extendHistory h p) =
      stepStreamingState (τ t) (runStreamingState seedDec τ h) p.val := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 1 ht2).elim
  | succ t => cases t with
    | zero => exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht2)).elim
    | succ s => cases s <;> rfl

private lemma getD_set_push_nat {s : ℕ} {xs : Array ℕ} (hsz : xs.size = s)
    (p : Fin s) (val : ℕ) (w : Fin (s + 1)) :
    ((xs.setIfInBounds p.val val).push 1).getD w.val 0 =
      Fin.lastCases 1 (fun u ↦ if u = p then val else xs.getD u.val 0) w := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_setIfInBounds, hsz]
  induction w using Fin.lastCases with
  | last => simp
  | cast u =>
    simp only [Fin.lastCases_castSucc, Fin.val_castSucc, Nat.ne_of_lt u.isLt, ite_false,
      Array.getElem?_setIfInBounds]
    by_cases hup : u = p
    · subst hup; simp [hsz, u.isLt]
    · have hne : p.val ≠ u.val := fun h ↦ hup (Fin.ext h.symm)
      simp [hup, hne, Array.getD_eq_getD_getElem?]

private lemma getD_push_bool {s : ℕ} {xs : Array Bool} (hsz : xs.size = s) (b : Bool)
    (w : Fin (s + 1)) :
    (xs.push b).getD w.val false = Fin.lastCases b (fun u ↦ xs.getD u.val false) w := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, hsz]
  induction w using Fin.lastCases with
  | last => simp
  | cast u =>
    simp [Fin.lastCases_castSucc, Fin.val_castSucc, Nat.ne_of_lt u.isLt,
      Array.getD_eq_getD_getElem?]

private lemma getD_set_push_bool {s : ℕ} {xs : Array Bool} (hsz : xs.size = s)
    (p : Fin s) (a b : Bool) (w : Fin (s + 1)) :
    ((xs.setIfInBounds p.val a).push b).getD w.val false =
      Fin.lastCases b (fun u ↦ if u = p then a else xs.getD u.val false) w := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_setIfInBounds, hsz]
  induction w using Fin.lastCases with
  | last => simp
  | cast u =>
    simp only [Fin.lastCases_castSucc, Fin.val_castSucc, Nat.ne_of_lt u.isLt, ite_false,
      Array.getElem?_setIfInBounds]
    by_cases hup : u = p
    · subst hup; simp [hsz, u.isLt]
    · have hne : p.val ≠ u.val := fun h ↦ hup (Fin.ext h.symm)
      simp [hup, hne, Array.getD_eq_getD_getElem?]

/-- Exact agreement invariant between `runStreamingState` and `deg`, `unmatchedVerts`, and
`matchCard` of `thresholdDetPolicy seedDec τ` for all `t ≥ 2` and `h : TreeHistory t`. -/
theorem runStreamingState_invariant (seedDec : Bool) (τ : ℕ → ℕ) {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) :
    (runStreamingState seedDec τ h).degrees.size = t ∧
      (runStreamingState seedDec τ h).matched.size = t ∧
      (∀ v : Fin t, (runStreamingState seedDec τ h).degrees.getD v.val 0 = deg h v) ∧
      (∀ v : Fin t,
        (runStreamingState seedDec τ h).matched.getD v.val false = false ↔
          v ∈ unmatchedVerts (thresholdDetPolicy seedDec τ) h) ∧
      (runStreamingState seedDec τ h).matchCount = matchCard (thresholdDetPolicy seedDec τ) h := by
  refine treeHistoryRec (motive := fun {s} hs ↦
      (runStreamingState seedDec τ hs).degrees.size = s ∧
      (runStreamingState seedDec τ hs).matched.size = s ∧
      (∀ v : Fin s, (runStreamingState seedDec τ hs).degrees.getD v.val 0 = deg hs v) ∧
      (∀ v : Fin s,
        (runStreamingState seedDec τ hs).matched.getD v.val false = false ↔
          v ∈ unmatchedVerts (thresholdDetPolicy seedDec τ) hs) ∧
      (runStreamingState seedDec τ hs).matchCount = matchCard (thresholdDetPolicy seedDec τ) hs)
    ?_ ?_ ht2 h
  · rw [runStreamingState_init, initStreamingState_def]
    refine ⟨rfl, rfl, fun v ↦ by fin_cases v <;> simp,
      fun v ↦ by rw [unmatchedVerts_two]; fin_cases v <;> cases seedDec <;> simp,
      by rw [matchCard_two]; cases seedDec <;> simp⟩
  · intro s hs2 h' p ⟨hdsz, hmsz, hdeg, hunm, hcnt⟩
    have hsz := stepStreamingState_size (τ s) (runStreamingState seedDec τ h') p.val
    rw [runStreamingState_extendHistory seedDec τ hs2]
    have hacc_iff :
        (!(runStreamingState seedDec τ h').matched.getD p.val false &&
            decide ((runStreamingState seedDec τ h').degrees.getD p.val 0 ≤ τ s)) = true ↔
          p ∈ unmatchedVerts (thresholdDetPolicy seedDec τ) h' ∧
            (thresholdDetPolicy seedDec τ).acceptDec s h'
              (unmatchedVerts (thresholdDetPolicy seedDec τ) h') p = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', hunm p, thresholdDetPolicy_acceptDec, hdeg p]
    refine ⟨by omega, by omega, fun w ↦ ?_, fun w ↦ ?_, ?_⟩
    · rw [stepStreamingState_def]
      dsimp only
      rw [getD_set_push_nat hdsz p ((runStreamingState seedDec τ h').degrees.getD p.val 0 + 1) w]
      induction w using Fin.lastCases with
      | last => simp [deg_extendHistory_last hs2]
      | cast u =>
        simp only [Fin.lastCases_castSucc, deg_extendHistory_castSucc hs2]
        by_cases hup : u = p <;> simp [hup, hdeg]
    · rw [unmatchedVerts_extendHistory _ hs2 h' p, stepStreamingState_def]
      dsimp only
      by_cases hacc :
          (!(runStreamingState seedDec τ h').matched.getD p.val false &&
              decide ((runStreamingState seedDec τ h').degrees.getD p.val 0 ≤ τ s)) = true
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hacc).elim),
          ite_eq_left_iff.mpr (fun hnot ↦ (hnot (hacc_iff.mp hacc)).elim),
          getD_set_push_bool hmsz p true true w]
        induction w using Fin.lastCases with
        | last => simp [acceptUnmatched_def]
        | cast u =>
          simp only [Fin.lastCases_castSucc, acceptUnmatched_def, Finset.mem_map,
            Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, Finset.mem_erase, ne_eq]
          by_cases hup : u = p
          · simp [hup]
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hup h).elim), hunm u]
            simp [hup]
      · have hacc_false : ¬ (p ∈ unmatchedVerts (thresholdDetPolicy seedDec τ) h' ∧
            (thresholdDetPolicy seedDec τ).acceptDec s h'
              (unmatchedVerts (thresholdDetPolicy seedDec τ) h') p = true) :=
          fun hcond ↦ hacc (hacc_iff.mpr hcond)
        rw [ite_eq_right_iff.mpr (fun hmem ↦ (hacc hmem).elim),
          ite_eq_right_iff.mpr (fun hmem ↦ (hacc_false hmem).elim), getD_push_bool hmsz false w]
        induction w using Fin.lastCases with
        | last => simp [rejectUnmatched_def]
        | cast u =>
          simp only [Fin.lastCases_castSucc, rejectUnmatched_def, Finset.mem_insert,
            Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, hunm]
          exact ⟨Or.inr, fun hdisj ↦ hdisj.elim (fun hl ↦ ((Fin.castSucc_lt_last u).ne hl).elim) id⟩
    · rw [matchCard_extendHistory _ hs2 h' p, stepStreamingState_def]
      dsimp only
      by_cases hacc :
          (!(runStreamingState seedDec τ h').matched.getD p.val false &&
              decide ((runStreamingState seedDec τ h').degrees.getD p.val 0 ≤ τ s)) = true
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hacc).elim),
          ite_eq_left_iff.mpr (fun hnot ↦ (hnot (hacc_iff.mp hacc)).elim), hcnt]
      · have hacc_false : ¬ (p ∈ unmatchedVerts (thresholdDetPolicy seedDec τ) h' ∧
            (thresholdDetPolicy seedDec τ).acceptDec s h'
              (unmatchedVerts (thresholdDetPolicy seedDec τ) h') p = true) :=
          fun hcond ↦ hacc (hacc_iff.mpr hcond)
        rw [ite_eq_right_iff.mpr (fun hmem ↦ (hacc hmem).elim),
          ite_eq_right_iff.mpr (fun hmem ↦ (hacc_false hmem).elim), hcnt, add_zero]

/-- Streaming array size identity `degrees.size = t ∧ matched.size = t` for `t ≥ 2`. -/
theorem runStreamingState_size (seedDec : Bool) (τ : ℕ → ℕ) {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) :
    (runStreamingState seedDec τ h).degrees.size = t ∧
      (runStreamingState seedDec τ h).matched.size = t :=
  ⟨(runStreamingState_invariant seedDec τ ht2 h).1,
   (runStreamingState_invariant seedDec τ ht2 h).2.1⟩

/-- Exact degree agreement between `runStreamingState` and `deg h v` for `t ≥ 2`. -/
theorem runStreamingState_deg (seedDec : Bool) (τ : ℕ → ℕ) {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) (v : Fin t) :
    (runStreamingState seedDec τ h).degrees.getD v.val 0 = deg h v :=
  (runStreamingState_invariant seedDec τ ht2 h).2.2.1 v

/-- Exact unmatched-flag agreement between `runStreamingState` and `unmatchedVerts`. -/
theorem runStreamingState_unmatched_iff (seedDec : Bool) (τ : ℕ → ℕ) {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) (v : Fin t) :
    (runStreamingState seedDec τ h).matched.getD v.val false = false ↔
      v ∈ unmatchedVerts (thresholdDetPolicy seedDec τ) h :=
  (runStreamingState_invariant seedDec τ ht2 h).2.2.2.1 v

/-- Exact matching-cardinality agreement between `runStreamingState` and `matchCard`. -/
theorem runStreamingState_matchCount (seedDec : Bool) (τ : ℕ → ℕ) {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) :
    (runStreamingState seedDec τ h).matchCount = matchCard (thresholdDetPolicy seedDec τ) h :=
  (runStreamingState_invariant seedDec τ ht2 h).2.2.2.2

/-- Streaming storage equals `2 * t` at time `t ≥ 2`. -/
theorem streamingStorage_runStreamingState (seedDec : Bool) (τ : ℕ → ℕ) {t : ℕ} (ht2 : 2 ≤ t)
    (h : TreeHistory t) :
    streamingStorage (runStreamingState seedDec τ h) = 2 * t := by
  have hsz := runStreamingState_size seedDec τ ht2 h
  rw [streamingStorage_def, hsz.1, hsz.2]; omega

/-- Linear `2 * n` upper bound on streaming array storage for any `2 ≤ t ≤ n`. -/
theorem streamingStorage_runStreamingState_le (seedDec : Bool) (τ : ℕ → ℕ) {t n : ℕ}
    (ht2 : 2 ≤ t) (htn : t ≤ n) (h : TreeHistory t) :
    streamingStorage (runStreamingState seedDec τ h) ≤ 2 * n := by
  rw [streamingStorage_runStreamingState seedDec τ ht2 h]; omega

/-- Asymptotic `O(n)` bound for the `2 * n` streaming storage capacity. -/
theorem isBigO_streamingStorage :
    (fun n : ℕ ↦ ((2 * n : ℕ) : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  push_cast; linarith

/-- End-to-end equivalence connecting `bellmanTwoRowDP Qr`, the streaming policy
`thresholdDetPolicy`, `runStreamingState`, and `thresholdPolicy Q` on `2 ≤ s < n`. -/
theorem bellmanTwoRowDP_streaming_equiv {n : ℕ} (hn2 : 2 ≤ n) {Qr : AffineForecastRat n}
    {Q : AffineForecast n} (hCast : Qr.CastsTo Q) :
    let seedDec := decide (2 * (bellmanTwoRowDP Qr).curRow.getD 0 0 ≤ 1)
    let τ := fun s ↦ (bellmanTwoRowDP Qr).thresholds.getD (s - 2) 0
    (thresholdDetPolicy seedDec τ).toOnlinePolicy.seedProb = (thresholdPolicy Q).seedProb ∧
      (∀ {s : ℕ}, 2 ≤ s → s < n → ∀ (h : TreeHistory s) (U : Finset (Fin s)) (v : Fin s),
        (thresholdDetPolicy seedDec τ).toOnlinePolicy.acceptProb s h U v =
          (thresholdPolicy Q).acceptProb s h U v) ∧
      (∀ {t : ℕ}, 2 ≤ t → t ≤ n → ∀ (h : TreeHistory t),
        (runStreamingState seedDec τ h).matchCount = matchCard (thresholdDetPolicy seedDec τ) h ∧
          streamingStorage (runStreamingState seedDec τ h) ≤ 2 * n) := by
  dsimp only
  have hseed :
      decide (2 * (bellmanTwoRowDP Qr).curRow.getD 0 0 ≤ 1) = true ↔ 2 * bellmanB Q 2 1 ≤ 1 := by
    have hq := (Rat.cast_le (K := ℝ)
      (p := 2 * (bellmanTwoRowDP Qr).curRow.getD 0 0) (q := 1)).symm
    push_cast at hq
    rw [(bellmanTwoRowDP_init_correct hn2 hCast).1] at hq
    rw [decide_eq_true_eq, hq]
  have hτ : ∀ s, 2 ≤ s → s < n → (bellmanTwoRowDP Qr).thresholds.getD (s - 2) 0 =
      acceptThreshold Q s := by
    intro s hs2 hsn
    obtain ⟨hlt, htau⟩ := bellmanTwoRowDP_threshold_eq hCast hs2 hsn
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, htau]
  have hpol := thresholdDetPolicy_toOnlinePolicy_eq_thresholdPolicy
    (decide (2 * (bellmanTwoRowDP Qr).curRow.getD 0 0 ≤ 1)) hseed _ hτ
  exact ⟨hpol.1, hpol.2, fun {t} ht2 htn h ↦
    ⟨runStreamingState_matchCount _ _ ht2 h, streamingStorage_runStreamingState_le _ _ ht2 htn h⟩⟩

/-! ### 3. Bisection and pilot-and-commit operation and storage bounds -/

/-- Exact arithmetic operation count for evaluating `expectedLeafCountRat k q` recursively. -/
def leafMeanOps : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | s + 3 => leafMeanOps (s + 2) + 10

/-- Base values for `leafMeanOps`. -/
@[simp] theorem leafMeanOps_zero : leafMeanOps 0 = 0 := by unfold leafMeanOps; rfl
@[simp] theorem leafMeanOps_one : leafMeanOps 1 = 0 := by unfold leafMeanOps; rfl
@[simp] theorem leafMeanOps_two : leafMeanOps 2 = 0 := by unfold leafMeanOps; rfl

/-- Step recurrence `leafMeanOps (t + 1) = leafMeanOps t + 10` for `t ≥ 2`. -/
@[simp] theorem leafMeanOps_succ {t : ℕ} (ht2 : 2 ≤ t) :
    leafMeanOps (t + 1) = leafMeanOps t + 10 := by
  cases t with
  | zero => exact (Nat.not_succ_le_zero 1 ht2).elim
  | succ t => cases t with
    | zero => exact (Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ ht2)).elim
    | succ s => rfl

/-- Closed-form identity `leafMeanOps k = 10 * (k - 2)`. -/
theorem leafMeanOps_eq (k : ℕ) : leafMeanOps k = 10 * (k - 2) := by
  induction k with
  | zero => rfl
  | succ t ih =>
    by_cases ht2 : 2 ≤ t
    · rw [leafMeanOps_succ ht2, ih]; omega
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : t ≤ 1) with rfl | rfl <;> simp

/-- Exact arithmetic and comparison operation count of `bisectLeafEstimator k L η`. -/
def bisectOps (k : ℕ) (η : ℚ) : ℕ :=
  bisectSteps η * (leafMeanOps k + 3)

/-- Definitional expansion of `bisectOps`. -/
theorem bisectOps_def (k : ℕ) (η : ℚ) :
    bisectOps k η = bisectSteps η * (leafMeanOps k + 3) := by
  unfold bisectOps; rfl

/-- Elementary lower bound `1 / 2 ≤ Real.log 2` derived from `one_le_log_of_four_le`. -/
theorem one_div_two_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h4 : 1 ≤ Real.log ((4 : ℕ) : ℝ) := one_le_log_of_four_le le_rfl
  have hlog4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

/-- Logarithmic upper bound on `bisectSteps η` for `0 < η < 1`. -/
theorem bisectSteps_le_one_add_div_log_two {η : ℚ} (hη0 : 0 < η) (hη1 : η < 1) :
    (bisectSteps η : ℝ) ≤ 1 + Real.log (1 / (η : ℝ)) / Real.log 2 := by
  rw [bisectSteps_def, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hη0 h).elim)]
  set m : ℕ := ⌈(1 / η : ℚ)⌉₊
  have hm_gt_one : 1 < m := Nat.lt_ceil.mpr (by exact_mod_cast one_lt_one_div hη0 hη1)
  have hc_pos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide : 1 < 2) hm_gt_one
  have hpow_lt_m : 2 ^ (Nat.clog 2 m - 1) < m :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt hc_pos Nat.zero_lt_one)
  have hpow_le_m1 : 2 ^ (Nat.clog 2 m - 1) ≤ m - 1 := by omega
  have hm_lt : (m : ℝ) < (1 / (η : ℝ)) + 1 := by
    have hr : (m : ℝ) < ((1 / η + 1 : ℚ) : ℝ) := by
      exact_mod_cast Nat.ceil_lt_add_one (by positivity : (0 : ℚ) ≤ 1 / η)
    push_cast at hr; exact hr
  have hpow_lt_inv : (2 : ℝ) ^ (Nat.clog 2 m - 1) < 1 / (η : ℝ) := by
    have h1 : ((2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hpow_le_m1
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h1
    push_cast at h1; linarith
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) one_div_two_le_log_two
  have hlog_le := Real.log_le_log (by positivity) (le_of_lt hpow_lt_inv)
  rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 m), Nat.cast_one] at hlog_le
  linarith [(le_div_iff₀ hlog2_pos).mpr hlog_le]

/-- Linear-in-log bound `bisectSteps η ≤ 2 * (1 + Real.log (1 / η))` for `0 < η < 1`. -/
theorem bisectSteps_le_mul_one_add_log {η : ℚ} (hη0 : 0 < η) (hη1 : η < 1) :
    (bisectSteps η : ℝ) ≤ 2 * (1 + Real.log (1 / (η : ℝ))) := by
  have hlog_step := bisectSteps_le_one_add_div_log_two hη0 hη1
  have hinv_gt_one : (1 : ℝ) < 1 / (η : ℝ) := by
    have hr : (1 : ℝ) < ((1 / η : ℚ) : ℝ) := by exact_mod_cast one_lt_one_div hη0 hη1
    push_cast at hr; exact hr
  have hlog_nonneg : 0 ≤ Real.log (1 / (η : ℝ)) := Real.log_nonneg (le_of_lt hinv_gt_one)
  have hdiv_le : Real.log (1 / (η : ℝ)) / Real.log 2 ≤ 2 * Real.log (1 / (η : ℝ)) := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) one_div_two_le_log_two)]
    nlinarith [one_div_two_le_log_two]
  linarith

/-- Pure logarithmic bound `bisectSteps η ≤ 4 * Real.log (1 / η)` for `0 < η ≤ 1 / 2`. -/
theorem bisectSteps_le_mul_log {η : ℚ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) :
    (bisectSteps η : ℝ) ≤ 4 * Real.log (1 / (η : ℝ)) := by
  have hlog_step := bisectSteps_le_one_add_div_log_two hη0 (lt_of_le_of_lt hη2 (by norm_num))
  have h2_le : (2 : ℝ) ≤ 1 / (η : ℝ) := by
    have hη_r : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
    have hη2_r : (η : ℝ) ≤ (1 / 2 : ℚ) := by exact_mod_cast hη2
    push_cast at hη2_r; rw [le_div_iff₀ hη_r]; linarith
  have hlog_ge : Real.log 2 ≤ Real.log (1 / (η : ℝ)) := Real.log_le_log (by norm_num) h2_le
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) one_div_two_le_log_two
  have h1_le : 1 ≤ Real.log (1 / (η : ℝ)) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
  have hdiv_le : Real.log (1 / (η : ℝ)) / Real.log 2 ≤ 2 * Real.log (1 / (η : ℝ)) := by
    rw [div_le_iff₀ hlog2_pos]
    nlinarith [one_div_two_le_log_two, le_trans (le_of_lt hlog2_pos) hlog_ge]
  linarith

/-- `O(k * (1 + log(1 / η)))` arithmetic op bound for `bisectOps k η` (`2 ≤ k`, `0 < η < 1`). -/
theorem bisectOps_le_mul_one_add_log {k : ℕ} (hk2 : 2 ≤ k) {η : ℚ} (hη0 : 0 < η) (hη1 : η < 1) :
    (bisectOps k η : ℝ) ≤ 20 * (k : ℝ) * (1 + Real.log (1 / (η : ℝ))) := by
  rw [bisectOps_def, leafMeanOps_eq]
  have hstep := bisectSteps_le_mul_one_add_log hη0 hη1
  have hleaf_le : ((10 * (k - 2) + 3 : ℕ) : ℝ) ≤ 10 * (k : ℝ) := by
    exact_mod_cast (by omega : 10 * (k - 2) + 3 ≤ 10 * k)
  have hinv_gt_one : (1 : ℝ) < 1 / (η : ℝ) := by
    have hr : (1 : ℝ) < ((1 / η : ℚ) : ℝ) := by exact_mod_cast one_lt_one_div hη0 hη1
    push_cast at hr; exact hr
  have hlog_nonneg : 0 ≤ 1 + Real.log (1 / (η : ℝ)) := by
    linarith [Real.log_nonneg (le_of_lt hinv_gt_one)]
  have h1 := mul_le_mul hstep hleaf_le (by positivity) (by linarith)
  push_cast at h1 ⊢; linarith

/-- `O(k * log(1 / η))` arithmetic op bound for `bisectOps k η` (`2 ≤ k`, `0 < η ≤ 1 / 2`). -/
theorem bisectOps_le_mul_log {k : ℕ} (hk2 : 2 ≤ k) {η : ℚ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) :
    (bisectOps k η : ℝ) ≤ 40 * (k : ℝ) * Real.log (1 / (η : ℝ)) := by
  rw [bisectOps_def, leafMeanOps_eq]
  have hstep := bisectSteps_le_mul_log hη0 hη2
  have hleaf_le : ((10 * (k - 2) + 3 : ℕ) : ℝ) ≤ 10 * (k : ℝ) := by
    exact_mod_cast (by omega : 10 * (k - 2) + 3 ≤ 10 * k)
  have h2_le : (2 : ℝ) ≤ 1 / (η : ℝ) := by
    have hη_r : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
    have hη2_r : (η : ℝ) ≤ (1 / 2 : ℚ) := by exact_mod_cast hη2
    push_cast at hη2_r; rw [le_div_iff₀ hη_r]; linarith
  have hlog_nonneg : 0 ≤ Real.log (1 / (η : ℝ)) := Real.log_nonneg (by linarith)
  have h1 := mul_le_mul hstep hleaf_le (by positivity) (by linarith)
  push_cast at h1 ⊢; linarith

/-- Specialized `O(k * log n)` bisection operation bound at precision `η = 1 / n` (`4 ≤ n`). -/
theorem bisectOps_inv_nat_le {n k : ℕ} (hn4 : 4 ≤ n) (hk2 : 2 ≤ k) :
    (bisectOps k (1 / (n : ℚ)) : ℝ) ≤ 40 * (k : ℝ) * Real.log (n : ℝ) := by
  have hn_pos_q : (0 : ℚ) < 1 / (n : ℚ) :=
    one_div_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hn_le_half : (1 / (n : ℚ) : ℚ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
  have hbis := bisectOps_le_mul_log hk2 hn_pos_q hn_le_half
  have hinv_eq : (1 : ℝ) / ((1 / (n : ℚ) : ℚ) : ℝ) = (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  rwa [hinv_eq] at hbis

/-- Asymptotic `O(n^{2/3} log n)` bisection estimation complexity for `k = pilotSize n`. -/
theorem isBigO_bisectOps_pilotSize :
    (fun n : ℕ ↦ (bisectOps (pilotSize n) (1 / (n : ℚ)) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 160 (Filter.eventually_atTop.mpr ⟨4, fun n hn4 ↦ ?_⟩)
  have hk4 := four_le_pilotSize hn4
  have hbis := bisectOps_inv_nat_le hn4 (by omega : 2 ≤ pilotSize n)
  have hk_hi : (pilotSize n : ℝ) ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := pilotSize_le_four_mul_rpow hn4
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hrhs_nonneg : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlog_nonneg
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  have hmul := mul_le_mul_of_nonneg_right hk_hi hlog_nonneg
  linarith

/-- Total arithmetic operation count of the single-switch pilot-and-commit policy. -/
def pilotCommitTotalOps (n k : ℕ) (η : ℚ) : ℕ :=
  k + bisectOps k η + bellmanTwoRowDPOps n + (n - k) * arrivalOps

/-- Definitional expansion of `pilotCommitTotalOps`. -/
theorem pilotCommitTotalOps_def (n k : ℕ) (η : ℚ) :
    pilotCommitTotalOps n k η =
      k + bisectOps k η + bellmanTwoRowDPOps n + (n - k) * arrivalOps := by
  unfold pilotCommitTotalOps; rfl

/-- Total stored entry count of the single-switch pilot-and-commit policy. -/
def pilotCommitStorage (n : ℕ) : ℕ :=
  bellmanDPStorage n + 2 * n

/-- Definitional expansion of `pilotCommitStorage`. -/
theorem pilotCommitStorage_def (n : ℕ) :
    pilotCommitStorage n = bellmanDPStorage n + 2 * n := by
  unfold pilotCommitStorage; rfl

/-- Finite-horizon `O(n^2)` upper bound on `pilotCommitTotalOps` at `k = pilotSize n`, `η = 1 / n`.
-/
theorem pilotCommitTotalOps_pilotSize_le {n : ℕ} (hn4 : 4 ≤ n) :
    (pilotCommitTotalOps n (pilotSize n) (1 / (n : ℚ)) : ℝ) ≤ 175 * (n : ℝ) ^ 2 := by
  rw [pilotCommitTotalOps_def]
  have hk4 := four_le_pilotSize hn4
  have hbis := bisectOps_inv_nat_le hn4 (by omega : 2 ≤ pilotSize n)
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hk_hi : (pilotSize n : ℝ) ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / 3) := pilotSize_le_four_mul_rpow hn4
  have hrpow_le : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) :=
    (one_le_rpow_two_div_three_and_le (by omega)).2
  have hbis_sq : (bisectOps (pilotSize n) (1 / (n : ℚ)) : ℝ) ≤ 160 * (n : ℝ) ^ 2 := by
    have hmul := mul_le_mul (by linarith : 40 * (pilotSize n : ℝ) ≤ 160 * (n : ℝ))
      hlog_le hlog_nonneg (by positivity)
    linarith
  have hk_sq : (pilotSize n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hk_r : (pilotSize n : ℝ) ≤ (n : ℝ) := by exact_mod_cast pilotSize_le n
    nlinarith
  have hdp_sq : (bellmanTwoRowDPOps n : ℝ) ≤ 10 * (n : ℝ) ^ 2 := by
    exact_mod_cast bellmanTwoRowDPOps_le n
  have harr_sq : (((n - pilotSize n) * arrivalOps : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
    have hnat : (n - pilotSize n) * arrivalOps ≤ n * 4 := by
      rw [arrivalOps_def]; exact Nat.mul_le_mul_right 4 (Nat.sub_le _ _)
    have hreal : (((n - pilotSize n) * arrivalOps : ℕ) : ℝ) ≤ (n : ℝ) * 4 := by
      exact_mod_cast hnat
    nlinarith
  simp only [Nat.cast_add]; linarith

/-- Asymptotic `O(n^2)` total operation count for the pilot-and-commit policy. -/
theorem isBigO_pilotCommitTotalOps :
    (fun n : ℕ ↦ (pilotCommitTotalOps n (pilotSize n) (1 / (n : ℚ)) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 175 (Filter.eventually_atTop.mpr ⟨4, fun n hn4 ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact pilotCommitTotalOps_pilotSize_le hn4

/-- Linear `5 * n` upper bound on `pilotCommitStorage n`. -/
theorem pilotCommitStorage_le (n : ℕ) : pilotCommitStorage n ≤ 5 * n := by
  rw [pilotCommitStorage_def]; have := bellmanDPStorage_le n; omega

/-- Asymptotic `O(n)` storage bound for the pilot-and-commit policy. -/
theorem isBigO_pilotCommitStorage :
    (fun n : ℕ ↦ (pilotCommitStorage n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 5 (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast pilotCommitStorage_le n

/-! ### 4. Geometric-epoch operation and storage complexity (`O(n^2 log n)`, `O(n)`) -/

/-- Dyadic geometric update epochs `{2^j | 4 ≤ 2^j < n}` on horizon `n`. -/
def epochList (n : ℕ) : List ℕ :=
  (List.range (Nat.clog 2 n - 2)).map (fun i ↦ 2 ^ (i + 2))

/-- Definitional expansion of `epochList`. -/
theorem epochList_def (n : ℕ) :
    epochList n = (List.range (Nat.clog 2 n - 2)).map (fun i ↦ 2 ^ (i + 2)) := by
  unfold epochList; rfl

/-- Exact membership characterization of `epochList n` as powers of `2` in `[4, n)`. -/
theorem mem_epochList_iff (n k : ℕ) :
    k ∈ epochList n ↔ 4 ≤ k ∧ k < n ∧ ∃ j, k = 2 ^ j := by
  rw [epochList_def, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact ⟨Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ i + 2),
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by omega), i + 2, rfl⟩
  · rintro ⟨hk4, hkn, j, rfl⟩
    have hj2 : 2 ≤ j := by
      by_contra hlt
      have : 2 ^ j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have hj_lt : j < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hkn
    exact ⟨j - 2, List.mem_range.mpr (by omega), by congr 1; omega⟩

/-- For `4 ≤ t < n`, the most recent dyadic epoch `lastEpoch t` belongs to `epochList n`. -/
theorem lastEpoch_mem_epochList {t n : ℕ} (ht4 : 4 ≤ t) (htn : t < n) :
    lastEpoch t ∈ epochList n := by
  rw [mem_epochList_iff]
  exact ⟨four_le_lastEpoch ht4, lt_of_le_of_lt (lastEpoch_le (by omega)) htn,
    Nat.log 2 t, lastEpoch_def t⟩

/-- Logarithmic upper bound `(epochList n).length ≤ Nat.log 2 n` (`O(log n)` updates). -/
theorem epochList_length_le (n : ℕ) : (epochList n).length ≤ Nat.log 2 n := by
  rw [epochList_def, List.length_map, List.length_range]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hclog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_of_lt hlt)
    omega

/-- Bound `(Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ)` for `1 ≤ n`. -/
theorem nat_log_two_le_two_mul_log {n : ℕ} (hn1 : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  nlinarith [one_div_two_le_log_two, (Nat.cast_nonneg (Nat.log 2 n) : 0 ≤ (Nat.log 2 n : ℝ))]

/-- Asymptotic `O(log n)` bound on the number of dyadic geometric updates `(epochList n).length`.
-/
theorem isBigO_epochList_length :
    (fun n : ℕ ↦ ((epochList n).length : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
  have hlen : ((epochList n).length : ℝ) ≤ (Nat.log 2 n : ℝ) := by
    exact_mod_cast epochList_length_le n
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.log_nonneg hn1_r)]
  exact le_trans hlen (nat_log_two_le_two_mul_log hn1)

private lemma sum_epoch_range_add_four (m : ℕ) :
    ((List.range m).map (fun i ↦ 2 ^ (i + 2))).sum + 4 = 4 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
    have : 4 * 2 ^ (m + 1) = 4 * 2 ^ m + 4 * 2 ^ m := by ring
    omega

/-- Geometric series bound `(epochList n).sum ≤ 2 * n`. -/
theorem epochList_sum_le (n : ℕ) : (epochList n).sum ≤ 2 * n := by
  rw [epochList_def]
  set m := Nat.clog 2 n - 2
  have hid := sum_epoch_range_add_four m
  by_cases hm0 : m = 0
  · rw [hm0]; simp
  · have hpow_lt : 2 ^ (m + 1) < n :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (by dsimp [m]; omega)
    have : 4 * 2 ^ m = 2 * 2 ^ (m + 1) := by ring
    omega

/-- Real-cast geometric series bound `((epochList n).sum : ℝ) ≤ 2 * (n : ℝ)`. -/
theorem epochList_sum_real_le (n : ℕ) : ((epochList n).sum : ℝ) ≤ 2 * (n : ℝ) := by
  exact_mod_cast epochList_sum_le n

/-- Asymptotic `O(n)` bound on the sum of dyadic update times `(epochList n).sum`. -/
theorem isBigO_epochList_sum :
    (fun n : ℕ ↦ ((epochList n).sum : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact epochList_sum_real_le n

/-- Total leaf-count bisection estimation operations across all dyadic epochs in `epochList n`. -/
def epochEstOps (n : ℕ) : ℕ :=
  ((epochList n).map (fun k ↦ bisectOps k (1 / (n : ℚ)))).sum

/-- Definitional expansion of `epochEstOps`. -/
theorem epochEstOps_def (n : ℕ) :
    epochEstOps n = ((epochList n).map (fun k ↦ bisectOps k (1 / (n : ℚ)))).sum := by
  unfold epochEstOps; rfl

private lemma list_sum_cast_le_mul_sum (l : List ℕ) (f : ℕ → ℕ) (c : ℝ)
    (hfg : ∀ x ∈ l, (f x : ℝ) ≤ c * (x : ℝ)) :
    (((l.map f).sum : ℕ) : ℝ) ≤ c * (l.sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have ha := hfg a List.mem_cons_self
    have ht := ih (fun x hx ↦ hfg x (List.mem_cons_of_mem a hx))
    linarith

/-- Linear-times-log bound `epochEstOps n ≤ 80 * n * log n` for `4 ≤ n`. -/
theorem epochEstOps_le {n : ℕ} (hn4 : 4 ≤ n) :
    (epochEstOps n : ℝ) ≤ 80 * (n : ℝ) * Real.log (n : ℝ) := by
  rw [epochEstOps_def]
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hbound := list_sum_cast_le_mul_sum (epochList n) (fun k ↦ bisectOps k (1 / (n : ℚ)))
    (40 * Real.log (n : ℝ)) (fun k hk ↦ by
      have hk4 : 4 ≤ k := ((mem_epochList_iff n k).mp hk).1
      have hk_bis := bisectOps_inv_nat_le hn4 (by omega : 2 ≤ k)
      linarith)
  have hmul : 40 * Real.log (n : ℝ) * ((epochList n).sum : ℝ) ≤
      40 * Real.log (n : ℝ) * (2 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (epochList_sum_real_le n) (by positivity)
  linarith

/-- Asymptotic `O(n log n)` total estimation complexity across all geometric epochs. -/
theorem isBigO_epochEstOps :
    (fun n : ℕ ↦ (epochEstOps n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 80 (Filter.eventually_atTop.mpr ⟨4, fun n hn4 ↦ ?_⟩)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hrhs_nonneg : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg hn1)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg, ← mul_assoc]
  exact epochEstOps_le hn4

/-- Total arithmetic operations of the geometric-update policy on horizon `n`. -/
def geoUpdateTotalOps (n : ℕ) : ℕ :=
  epochEstOps n + (epochList n).length * bellmanTwoRowDPOps n + n * arrivalOps

/-- Definitional expansion of `geoUpdateTotalOps`. -/
theorem geoUpdateTotalOps_def (n : ℕ) :
    geoUpdateTotalOps n =
      epochEstOps n + (epochList n).length * bellmanTwoRowDPOps n + n * arrivalOps := by
  unfold geoUpdateTotalOps; rfl

/-- Total stored entries of the geometric-update policy on horizon `n`. -/
def geoUpdateStorage (n : ℕ) : ℕ :=
  bellmanDPStorage n + 2 * n

/-- Definitional expansion of `geoUpdateStorage`. -/
theorem geoUpdateStorage_def (n : ℕ) :
    geoUpdateStorage n = bellmanDPStorage n + 2 * n := by
  unfold geoUpdateStorage; rfl

/-- Finite-horizon `O(n^2 log n)` upper bound on `geoUpdateTotalOps n` for `4 ≤ n`. -/
theorem geoUpdateTotalOps_le {n : ℕ} (hn4 : 4 ≤ n) :
    (geoUpdateTotalOps n : ℝ) ≤ 104 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  rw [geoUpdateTotalOps_def]
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_four_le hn4
  have h1 : (epochEstOps n : ℝ) ≤ 80 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
    have hest := epochEstOps_le hn4
    have hmul := mul_le_mul_of_nonneg_right (by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2)
      (by linarith : 0 ≤ Real.log (n : ℝ))
    linarith
  have h2 : (((epochList n).length * bellmanTwoRowDPOps n : ℕ) : ℝ) ≤
      20 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
    have hlen : ((epochList n).length : ℝ) ≤ 2 * Real.log (n : ℝ) :=
      le_trans (by exact_mod_cast epochList_length_le n) (nat_log_two_le_two_mul_log (by omega))
    have hdp : (bellmanTwoRowDPOps n : ℝ) ≤ 10 * (n : ℝ) ^ 2 := by
      exact_mod_cast bellmanTwoRowDPOps_le n
    rw [Nat.cast_mul]
    have hmul := mul_le_mul hlen hdp (Nat.cast_nonneg _) (by positivity)
    linarith
  have h3 : ((n * arrivalOps : ℕ) : ℝ) ≤ 4 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
    rw [arrivalOps_def, Nat.cast_mul]
    have h1' : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2' : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) :=
      le_mul_of_one_le_right (sq_nonneg _) hlog1
    push_cast; linarith
  simp only [Nat.cast_add]; linarith

/-- Asymptotic `O(n^2 log n)` total arithmetic complexity for the geometric-update policy. -/
theorem isBigO_geoUpdateTotalOps :
    (fun n : ℕ ↦ (geoUpdateTotalOps n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 104 (Filter.eventually_atTop.mpr ⟨4, fun n hn4 ↦ ?_⟩)
  have hlog1 := one_le_log_of_four_le hn4
  have hrhs_nonneg : 0 ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  exact geoUpdateTotalOps_le hn4

/-- Linear `5 * n` upper bound on `geoUpdateStorage n`. -/
theorem geoUpdateStorage_le (n : ℕ) : geoUpdateStorage n ≤ 5 * n := by
  rw [geoUpdateStorage_def]; have := bellmanDPStorage_le n; omega

/-- Asymptotic `O(n)` storage complexity for the geometric-update policy. -/
theorem isBigO_geoUpdateStorage :
    (fun n : ℕ ↦ (geoUpdateStorage n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 5 (Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast geoUpdateStorage_le n

end Papers.arxiv_2609_40077

end
