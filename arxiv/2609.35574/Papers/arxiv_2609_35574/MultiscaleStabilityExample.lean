module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Ford, "Quantitative Stability,
   Coercivity and Uniqueness of Optimal Transport Plans", arXiv:2609.35574,
   https://arxiv.org/abs/2609.35574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35574.PlanDistance

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

/-!
# Multiscale Stability and Coercivity Example Construction

This module constructs the multiscale cell family, source measure $\rho$, target measures
$\mu_0, \mu_i$, optimal maps $T_0, T_i$, suboptimal candidate maps, marginal $W_r$ upper bounds,
and suboptimality deficit formula used for the sharpness theorems in Section 5.2 and Section 5.3
(`body.tex:1015-1344`) of `arXiv:2609.35574v1`, proved in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35574.aSeq`, `Papers.arxiv_2609_35574.hSeq`,
  `Papers.arxiv_2609_35574.cSeq`, `Papers.arxiv_2609_35574.sigmaSeq`: multiscale sequences
  and cell masses.
- `Papers.arxiv_2609_35574.cellSet`, `Papers.arxiv_2609_35574.cellPair`,
  `Papers.arxiv_2609_35574.cellUnion`, `Papers.arxiv_2609_35574.baseRadius`,
  `Papers.arxiv_2609_35574.baseRho`: compactly supported source measure satisfying
  $A(M, \theta)$.
- `Papers.arxiv_2609_35574.yPlus`, `Papers.arxiv_2609_35574.yMinus`,
  `Papers.arxiv_2609_35574.yHatPlus`, `Papers.arxiv_2609_35574.yHatMinus`,
  `Papers.arxiv_2609_35574.baseMuZero`, `Papers.arxiv_2609_35574.baseMuPert`: target measures.
- `Papers.arxiv_2609_35574.baseMapZero`, `Papers.arxiv_2609_35574.baseMapPert`,
  `Papers.arxiv_2609_35574.baseSuboptMap`: optimal and suboptimal transport maps, with
  quadratic optimality, `marginalW` bounds, and `inner_deficit_baseSuboptMap`.

## Source correspondence

- `body.tex` (`arXiv:2609.35574v1`, lines 1036--1344).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_35574

/-! ### 1. Multiscale Sequences and Separation Bounds -/

/-- Horizontal length and target offset sequence $a_n = l_n = (n + 20)^{-2}$. -/
def aSeq (n : ℕ) : ℝ := ((n + 20 : ℝ) ^ 2)⁻¹
/-- Definitional unfolding of `aSeq`. -/
theorem aSeq_def (n : ℕ) : aSeq n = ((n + 20 : ℝ) ^ 2)⁻¹ := by rfl
/-- Vertical thickness and target perturbation sequence $h_n = 2^{-(n + 20)}$. -/
def hSeq (n : ℕ) : ℝ := ((2 : ℝ) ^ (n + 20))⁻¹
/-- Definitional unfolding of `hSeq`. -/
theorem hSeq_def (n : ℕ) : hSeq n = ((2 : ℝ) ^ (n + 20))⁻¹ := by rfl
/-- Cluster center sequence $c_0 = 0$, $c_{n + 1} = c_n + 100 (a_n + a_{n + 1})$. -/
def cSeq : ℕ → ℝ
  | 0 => 0
  | n + 1 => cSeq n + 100 * (aSeq n + aSeq (n + 1))

/-- Strict positivity $a_n > 0$. -/
theorem aSeq_pos (n : ℕ) : 0 < aSeq n := by dsimp [aSeq]; positivity
/-- Strict positivity $h_n > 0$. -/
theorem hSeq_pos (n : ℕ) : 0 < hSeq n := by dsimp [hSeq]; positivity
/-- Upper bound $a_n \le 1$. -/
theorem aSeq_le_one (n : ℕ) : aSeq n ≤ 1 :=
  inv_le_one_of_one_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
/-- Upper bound $h_n \le 1$. -/
theorem hSeq_le_one (n : ℕ) : hSeq n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
/-- Antitonicity $m \le n \implies a_n \le a_m$. -/
theorem aSeq_antitone {m n : ℕ} (h : m ≤ n) : aSeq n ≤ aSeq m := by
  dsimp [aSeq]; refine inv_anti₀ (by positivity) ?_
  have : (m : ℝ) ≤ n := Nat.cast_le.mpr h; nlinarith [Nat.cast_nonneg (α := ℝ) m]
/-- Monotonicity $m \le n \implies c_m \le c_n$. -/
theorem cSeq_mono {m n : ℕ} (h : m ≤ n) : cSeq m ≤ cSeq n := by
  induction n with
  | zero => obtain rfl := Nat.le_zero.mp h; rfl
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · rfl
      · rw [cSeq]; linarith [ih (Nat.lt_succ_iff.mp hlt), aSeq_pos n, aSeq_pos (n + 1)]
/-- Nonnegativity $0 \le c_n$. -/
theorem cSeq_nonneg (n : ℕ) : 0 ≤ cSeq n := cSeq_mono (Nat.zero_le n)

/-- Separation inequality $100 h_n \le a_n$ (`\eqref{eq: constraint 2 on sequences}`). -/
theorem hundred_mul_hSeq_le_aSeq (n : ℕ) : 100 * hSeq n ≤ aSeq n := by
  have hpow : 100 * (n + 20 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n + 20) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
        have : (n + 1 + 20 : ℝ) ^ 2 ≤ 2 * (n + 20 : ℝ) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        calc 100 * (↑(n + 1) + 20 : ℝ) ^ 2 = 100 * (n + 1 + 20 : ℝ) ^ 2 := by push_cast; ring
          _ ≤ 2 * (2 : ℝ) ^ (n + 20) := by linarith
          _ = (2 : ℝ) ^ (n + 1 + 20) := by
              rw [show n + 1 + 20 = n + 20 + 1 by omega, pow_succ]; ring
  dsimp [hSeq, aSeq]; rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact hpow

/-- Cluster-center separation $100 (a_m + a_n) \le c_n - c_m$ for $m < n$
(`\eqref{eq: constraint 1 on sequences}`). -/
theorem cSeq_sub_ge {m n : ℕ} (h : m < n) : 100 * (aSeq m + aSeq n) ≤ cSeq n - cSeq m := by
  have h1 := cSeq_mono h; have h2 := aSeq_antitone h; rw [cSeq] at h1; linarith

private lemma summable_aSeq : Summable aSeq := by
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr one_lt_two
  rw [← summable_nat_add_iff 20] at h
  exact h.congr fun n ↦ by dsimp [aSeq]; push_cast; ring

private lemma cSeq_le_sum (n : ℕ) : cSeq n ≤ 200 * ∑' m, aSeq m := by
  have hsum : ∀ k, cSeq k ≤ 200 * ∑ i ∈ Finset.range k, aSeq i := fun k ↦ by
    induction k with
    | zero => simp [cSeq]
    | succ k ih => rw [cSeq, Finset.sum_range_succ]; linarith [aSeq_antitone (Nat.le_succ k)]
  exact (hsum n).trans (mul_le_mul_of_nonneg_left
    (summable_aSeq.sum_le_tsum (Finset.range n) fun m _ ↦ (aSeq_pos m).le) (by norm_num))

private lemma summable_aSeq_mul_hSeq_rpow {θ : ℝ} (hθ : 0 < θ) :
    Summable (fun n ↦ aSeq n * hSeq n ^ θ) :=
  summable_aSeq.of_nonneg_of_le
    (fun n ↦ mul_nonneg (aSeq_pos n).le (Real.rpow_nonneg (hSeq_pos n).le _))
    (fun n ↦ (mul_le_mul_of_nonneg_left (Real.rpow_le_one (hSeq_pos n).le
      (hSeq_le_one n) hθ.le) (aSeq_pos n).le).trans_eq (mul_one _))

private lemma tsum_aSeq_mul_hSeq_rpow_pos {θ : ℝ} (hθ : 0 < θ) :
    0 < ∑' n, aSeq n * hSeq n ^ θ :=
  (mul_pos (aSeq_pos 0) (Real.rpow_pos_of_pos (hSeq_pos 0) θ)).trans_le
    ((summable_aSeq_mul_hSeq_rpow hθ).le_tsum 0 fun n _ ↦
      mul_nonneg (aSeq_pos n).le (Real.rpow_nonneg (hSeq_pos n).le _))

/-! ### 2. Multiscale Cells, Base Source Measure, and Upper Ahlfors Bound -/

/-- Coordinate index $0$ in `Fin d` when $d \ge 2$. -/
def idx0 {d : ℕ} (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩
/-- Coordinate index $1$ in `Fin d` when $d \ge 2$. -/
def idx1 {d : ℕ} (hd : 2 ≤ d) : Fin d := ⟨1, by omega⟩
/-- Distinctness `idx0 hd ≠ idx1 hd`. -/
theorem idx0_ne_idx1 {d : ℕ} (hd : 2 ≤ d) : idx0 hd ≠ idx1 hd := by simp [idx0, idx1]

/-- Coordinate interval defining the `sgn` cell at scale `n`. -/
def cellInterval {d : ℕ} (hd : 2 ≤ d) (sgn : Bool) (n : ℕ) (i : Fin d) : Set ℝ :=
  if i = idx0 hd then
    if sgn then Set.Ioo (cSeq n + aSeq n) (cSeq n + 2 * aSeq n)
    else Set.Ioo (cSeq n - 2 * aSeq n) (cSeq n - aSeq n)
  else if i = idx1 hd then Set.Ioo (-(hSeq n / 2)) (hSeq n / 2) else Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)

/-- Definitional unfolding of `cellInterval`. -/
theorem cellInterval_def {d : ℕ} (hd : 2 ≤ d) (sgn : Bool) (n : ℕ) (i : Fin d) :
    cellInterval hd sgn n i =
      if i = idx0 hd then
        if sgn then Set.Ioo (cSeq n + aSeq n) (cSeq n + 2 * aSeq n)
        else Set.Ioo (cSeq n - 2 * aSeq n) (cSeq n - aSeq n)
      else if i = idx1 hd then Set.Ioo (-(hSeq n / 2)) (hSeq n / 2)
      else Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
  rfl

private lemma measurableSet_euc_box {d : ℕ} {A : Fin d → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet {x : Euc d | ∀ i, x i ∈ A i} :=
  (MeasurableSet.univ_pi' hA).preimage (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable

/-- Multiscale rectangular cell $R_n^+$ (`sgn = true`) or $R_n^-$ (`sgn = false`). -/
def cellSet {d : ℕ} (hd : 2 ≤ d) (sgn : Bool) (n : ℕ) : Set (Euc d) :=
  {x | ∀ i, x i ∈ cellInterval hd sgn n i}
/-- Definitional unfolding of `cellSet`. -/
theorem cellSet_def {d : ℕ} (hd : 2 ≤ d) (sgn : Bool) (n : ℕ) :
    cellSet hd sgn n = {x | ∀ i, x i ∈ cellInterval hd sgn n i} := by rfl
/-- Combined $n$-th cell pair $R_n^+ \cup R_n^-$. -/
def cellPair {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : Set (Euc d) :=
  cellSet hd true n ∪ cellSet hd false n
/-- Definitional unfolding of `cellPair`. -/
theorem cellPair_def {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    cellPair hd n = cellSet hd true n ∪ cellSet hd false n := by rfl
/-- Union $U = \bigcup_{n} (R_n^+ \cup R_n^-)$ of all multiscale cells. -/
def cellUnion {d : ℕ} (hd : 2 ≤ d) : Set (Euc d) := ⋃ n : ℕ, cellPair hd n
/-- Definitional unfolding of `cellUnion`. -/
theorem cellUnion_def {d : ℕ} (hd : 2 ≤ d) : cellUnion hd = ⋃ n : ℕ, cellPair hd n := by rfl

private lemma measurableSet_cellInterval {d : ℕ} (hd : 2 ≤ d) (sgn : Bool) (n : ℕ) (i : Fin d) :
    MeasurableSet (cellInterval hd sgn n i) := by
  dsimp [cellInterval]; split_ifs <;> exact measurableSet_Ioo
/-- Measurability of `cellSet hd sgn n`. -/
theorem measurableSet_cellSet {d : ℕ} (hd : 2 ≤ d) (sgn : Bool) (n : ℕ) :
    MeasurableSet (cellSet hd sgn n) := measurableSet_euc_box (measurableSet_cellInterval hd sgn n)
/-- Measurability of `cellPair hd n`. -/
theorem measurableSet_cellPair {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    MeasurableSet (cellPair hd n) :=
  (measurableSet_cellSet hd true n).union (measurableSet_cellSet hd false n)
/-- Measurability of `cellUnion hd`. -/
theorem measurableSet_cellUnion {d : ℕ} (hd : 2 ≤ d) : MeasurableSet (cellUnion hd) :=
  MeasurableSet.iUnion (measurableSet_cellPair hd)

/-- Coordinate bounds for points in `cellSet hd sgn n`. -/
theorem mem_cellSet_coord_bounds {d : ℕ} (hd : 2 ≤ d) {sgn : Bool} {n : ℕ}
    {x : Euc d} (hx : x ∈ cellSet hd sgn n) :
    |x (idx0 hd) - cSeq n| ≤ 2 * aSeq n ∧ |x (idx1 hd)| < hSeq n / 2 ∧
      (∀ i, i ≠ idx0 hd → i ≠ idx1 hd → |x i| < 1 / 2) := by
  have h0 := hx (idx0 hd); have h1 := hx (idx1 hd)
  simp only [cellInterval, ↓reduceIte, (idx0_ne_idx1 hd).symm] at h0 h1
  refine ⟨?_, abs_lt.mpr h1, fun i hi0 hi1 ↦ ?_⟩
  · cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] at h0 <;> rw [abs_le] <;>
      constructor <;> linarith [h0.1, h0.2, aSeq_pos n]
  · have hi := hx i; simp only [cellInterval, hi0, hi1, ↓reduceIte] at hi; exact abs_lt.mpr hi

/-- Disjointness of $R_n^+$ and $R_n^-$. -/
theorem cellSet_disjoint_sgn {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Disjoint (cellSet hd true n) (cellSet hd false n) := Set.disjoint_left.mpr fun _ hxt hxf ↦ by
  have ht := hxt (idx0 hd); have hf := hxf (idx0 hd)
  simp only [cellInterval, ↓reduceIte] at ht hf
  linarith [ht.1, hf.2, aSeq_pos n]

/-- Pairwise disjointness of distinct cell clusters $R_m^+ \cup R_m^-$ and $R_n^+ \cup R_n^-$. -/
theorem cellPair_disjoint {d : ℕ} (hd : 2 ≤ d) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (cellPair hd m) (cellPair hd n) := by
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hmn.symm)).symm
  rw [Set.disjoint_left]; intro x hxm hxn
  have hbx : |x (idx0 hd) - cSeq m| ≤ 2 * aSeq m :=
    hxm.elim (fun h ↦ (mem_cellSet_coord_bounds hd h).1) (fun h ↦ (mem_cellSet_coord_bounds hd h).1)
  have hby : |x (idx0 hd) - cSeq n| ≤ 2 * aSeq n :=
    hxn.elim (fun h ↦ (mem_cellSet_coord_bounds hd h).1) (fun h ↦ (mem_cellSet_coord_bounds hd h).1)
  linarith [cSeq_sub_ge hlt, (abs_le.mp hbx).2, (abs_le.mp hby).1, aSeq_pos m, aSeq_pos n]

/-- Bounding radius $R_0(d)$ of the closed ball containing the multiscale construction. -/
def baseRadius (d : ℕ) : ℝ := (d : ℝ) * (200 * ∑' m, aSeq m + 2) + 1
/-- Definitional unfolding of `baseRadius`. -/
theorem baseRadius_def (d : ℕ) : baseRadius d = (d : ℝ) * (200 * ∑' m, aSeq m + 2) + 1 := by rfl
/-- Strict positivity $0 < \mathrm{baseRadius}(d)$. -/
theorem baseRadius_pos (d : ℕ) : 0 < baseRadius d := by
  have : 0 ≤ ∑' m, aSeq m := tsum_nonneg fun m ↦ (aSeq_pos m).le; dsimp [baseRadius]; positivity

private lemma norm_le_baseRadius_of_coord_le {d : ℕ} (hd : 2 ≤ d) {x : Euc d}
    (hx : ∀ i, |x i| ≤ 200 * ∑' m, aSeq m + 2) : x ∈ Metric.closedBall 0 (baseRadius d) := by
  rw [Metric.mem_closedBall, dist_zero_right]; set B : ℝ := 200 * ∑' m, aSeq m + 2
  have hB : 0 ≤ B := by have : 0 ≤ ∑' m, aSeq m := tsum_nonneg fun m ↦ (aSeq_pos m).le; positivity
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  refine le_of_pow_le_pow_left₀ two_ne_zero (baseRadius_pos d).le ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin d, ‖x i‖ ^ 2
    _ ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_le_sq, abs_of_nonneg hB, abs_abs]; exact hx i
    _ = (d : ℝ) * B ^ 2 := by simp
    _ ≤ (d : ℝ) ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right hd2 (sq_nonneg B)
    _ ≤ baseRadius d ^ 2 := by
        have : (d : ℝ) * B ≤ baseRadius d := by dsimp [baseRadius, B]; linarith
        nlinarith [mul_nonneg (Nat.cast_nonneg d) hB]

private lemma cellUnion_subset_closedBall {d : ℕ} (hd : 2 ≤ d) :
    cellUnion hd ⊆ Metric.closedBall 0 (baseRadius d) := fun x hx ↦ by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  have hb := hn.elim (mem_cellSet_coord_bounds hd) (mem_cellSet_coord_bounds hd)
  refine norm_le_baseRadius_of_coord_le hd fun i ↦ ?_
  have : 0 ≤ ∑' m, aSeq m := tsum_nonneg fun m ↦ (aSeq_pos m).le
  by_cases hi0 : i = idx0 hd
  · subst hi0; rw [abs_le]; constructor <;>
      linarith [cSeq_le_sum n, cSeq_nonneg n, aSeq_le_one n, (abs_le.mp hb.1).1, (abs_le.mp hb.1).2]
  · by_cases hi1 : i = idx1 hd
    · subst hi1; linarith [hb.2.1, hSeq_le_one n]
    · linarith [hb.2.2 i hi0 hi1]

private def seriesS (θ : ℝ) : ℝ := ∑' n : ℕ, aSeq n * hSeq n ^ θ

/-- Normalization constant $Z_\theta$ for `baseRho hd θ`. -/
def normConst (θ : ℝ) : ℝ := (2 : ℝ) ^ (2 - θ) / θ * seriesS θ

/-- Cell mass $\sigma_n = \rho(R_n^+) = \rho(R_n^-)$. -/
def sigmaSeq (θ : ℝ) (n : ℕ) : ℝ := (aSeq n * hSeq n ^ θ) / (2 * seriesS θ)

private lemma seriesS_pos {θ : ℝ} (hθ : 0 < θ) : 0 < seriesS θ := tsum_aSeq_mul_hSeq_rpow_pos hθ

/-- Positivity of `normConst θ` for $0 < \theta$. -/
theorem normConst_pos {θ : ℝ} (hθ : 0 < θ) : 0 < normConst θ := by
  dsimp [normConst]; have := seriesS_pos hθ; positivity

/-- Positivity of `sigmaSeq θ n` for $0 < \theta$. -/
theorem sigmaSeq_pos {θ : ℝ} (hθ : 0 < θ) (n : ℕ) : 0 < sigmaSeq θ n := by
  dsimp [sigmaSeq]; have := aSeq_pos n; have := Real.rpow_pos_of_pos (hSeq_pos n) θ
  have := seriesS_pos hθ; positivity

private lemma two_mul_sigmaSeq_eq {θ : ℝ} (hθ : 0 < θ) :
    (fun n ↦ 2 * sigmaSeq θ n) = fun n ↦ (seriesS θ)⁻¹ * (aSeq n * hSeq n ^ θ) := by
  ext n; dsimp [sigmaSeq]; field_simp [(seriesS_pos hθ).ne']

private lemma summable_two_mul_sigmaSeq {θ : ℝ} (hθ : 0 < θ) :
    Summable (fun n ↦ 2 * sigmaSeq θ n) := by
  rw [two_mul_sigmaSeq_eq hθ]; exact (summable_aSeq_mul_hSeq_rpow hθ).mul_left _

private lemma tsum_two_mul_sigmaSeq {θ : ℝ} (hθ : 0 < θ) : ∑' n, 2 * sigmaSeq θ n = 1 := by
  rw [two_mul_sigmaSeq_eq hθ, tsum_mul_left, ← seriesS]; exact inv_mul_cancel₀ (seriesS_pos hθ).ne'

private lemma normConst_inv_mul_eq_sigmaSeq {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    (normConst θ)⁻¹ * aSeq n * (2 ^ (1 - θ) / θ * hSeq n ^ θ) = sigmaSeq θ n := by
  have h2 : (2 : ℝ) ^ (2 - θ) = 2 * (2 : ℝ) ^ (1 - θ) := by
    rw [show (2 : ℝ) - θ = 1 + (1 - θ) by ring, Real.rpow_add two_pos, Real.rpow_one]
  dsimp [normConst, sigmaSeq]; rw [h2]
  have h2r : (2 : ℝ) ^ (1 - θ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  field_simp [hθ.ne', (seriesS_pos hθ).ne', h2r]

/-- Exact formula `sigmaSeq θ n = aSeq n * hSeq n ^ θ / ((θ * 2^(θ - 1)) * normConst θ)`. -/
theorem sigmaSeq_eq_mul_normConst_inv {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    sigmaSeq θ n = (2 ^ (1 - θ) / (normConst θ * θ)) * aSeq n * hSeq n ^ θ := by
  rw [← normConst_inv_mul_eq_sigmaSeq hθ n]; ring

/-- Base multiscale source probability measure $\rho$ with density
$Z_\theta^{-1} |x_1|^{\theta - 1} \mathbf{1}_U$. -/
def baseRho {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) : Measure (Euc d) :=
  (volume.restrict (cellUnion hd)).withDensity
    fun x ↦ ENNReal.ofReal ((normConst θ)⁻¹ * |x (idx1 hd)| ^ (θ - 1))

private lemma lintegral_box_abs_rpow_pow {d : ℕ} (hd : 2 ≤ d) (c p : ℝ)
    {A : Fin d → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) :
    ∫⁻ x in {x : Euc d | ∀ i, x i ∈ A i}, ENNReal.ofReal (c * |x (idx1 hd)| ^ p) ∂volume =
      (∫⁻ t in A (idx1 hd), ENNReal.ofReal (c * |t| ^ p) ∂volume) *
        ∏ i ∈ Finset.univ.erase (idx1 hd), volume (A i) := by
  let B : Set (Euc d) := {x | ∀ i, x i ∈ A i}
  rw [← lintegral_indicator (measurableSet_euc_box hA),
    ← (PiLp.volume_preserving_toLp (ι := Fin d)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  let f : Fin d → ℝ → ℝ≥0∞ := fun i t ↦
    (A i).indicator (fun t ↦ if i = idx1 hd then ENNReal.ofReal (c * |t| ^ p) else 1) t
  have hfm : ∀ i, Measurable (f i) := fun i ↦ Measurable.indicator (by
    by_cases hi : i = idx1 hd <;> simp only [hi, ↓reduceIte]
    exacts [ENNReal.measurable_ofReal.comp
      (measurable_const.mul (continuous_abs.measurable.pow_const _)), measurable_const]) (hA i)
  have hfn : ∀ y : Fin d → ℝ,
      B.indicator (fun x : Euc d ↦ ENNReal.ofReal (c * |x (idx1 hd)| ^ p)) (WithLp.toLp 2 y) =
      ∏ i : Fin d, f i (y i) := fun y ↦ by
    by_cases hy : ∀ i, y i ∈ A i
    · rw [Set.indicator_of_mem (hy : WithLp.toLp 2 y ∈ B),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (idx1 hd)),
        show f (idx1 hd) (y (idx1 hd)) = ENNReal.ofReal (c * |y (idx1 hd)| ^ p) by
          simp [f, hy (idx1 hd)],
        Finset.prod_eq_one fun i hi ↦ by simp [f, hy i, Finset.ne_of_mem_erase hi], mul_one]
    · push Not at hy; obtain ⟨i₀, hi₀⟩ := hy
      rw [Set.indicator_of_notMem (s := B) (fun h ↦ hi₀ (h i₀)), eq_comm]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  rw [lintegral_congr hfn]
  change (∫⁻ y : Fin d → ℝ, ∏ i : Fin d, f i (y i) ∂Measure.pi fun _ ↦ volume) = _
  rw [TauCeti.lintegral_fintype_prod_eq_prod _ hfm,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (idx1 hd))]
  exact congr_arg₂ (· * ·) (by simp [f, lintegral_indicator (hA (idx1 hd))])
    (Finset.prod_congr rfl fun i hi ↦ by
      simp [f, Finset.ne_of_mem_erase hi, lintegral_indicator (hA i)])

private lemma lintegral_Ioo_zero_abs_rpow_eq {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    ∫⁻ t in Set.Ioo 0 r, ENNReal.ofReal (|t| ^ p) ∂volume =
      ENNReal.ofReal (r ^ (p + 1) / (p + 1)) := by
  have hcongr : ∫⁻ t in Set.Ioo 0 r, ENNReal.ofReal (|t| ^ p) ∂volume =
      ∫⁻ t in Set.Ioc 0 r, ENNReal.ofReal (t ^ p) ∂volume := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [abs_of_pos ht.1]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) hp).1
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl hp),
    Real.zero_rpow (by linarith), sub_zero]

private lemma lintegral_Ioo_neg_abs_rpow_eq {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    ∫⁻ t in Set.Ioo (-r) 0, ENNReal.ofReal (|t| ^ p) ∂volume =
      ENNReal.ofReal (r ^ (p + 1) / (p + 1)) := by
  let g : ℝ → ℝ≥0∞ := (Set.Ioo 0 r).indicator fun t ↦ ENNReal.ofReal (|t| ^ p)
  have hpre : (fun t : ℝ ↦ g (-t)) =
      (Set.Ioo (-r) 0).indicator fun t ↦ ENNReal.ofReal (|t| ^ p) := by
    ext t; by_cases ht : t ∈ Set.Ioo (-r) 0
    · simp [g, ht, show -t ∈ Set.Ioo 0 r from ⟨neg_pos.mpr ht.2, neg_lt.mp ht.1⟩, abs_neg]
    · simp [g, ht, show -t ∉ Set.Ioo 0 r from fun h ↦ ht ⟨neg_lt.mp h.2, neg_pos.mp h.1⟩]
  rw [← lintegral_indicator measurableSet_Ioo, ← hpre,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
      (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding g,
    lintegral_indicator measurableSet_Ioo, lintegral_Ioo_zero_abs_rpow_eq hp hr]

private lemma lintegral_Ico_zero_abs_rpow {p r : ℝ} (hp : -1 < p) (hr : 0 < r) :
    ∫⁻ t in Set.Ico 0 r, ENNReal.ofReal (|t| ^ p) ∂volume =
      ENNReal.ofReal (r ^ (p + 1) / (p + 1)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm, lintegral_Ioo_zero_abs_rpow_eq hp hr]

private lemma lintegral_Ioo_shift_abs_rpow_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (c : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∫⁻ t in Set.Ioo (c - η) (c + η), ENNReal.ofReal (|t| ^ (θ - 1)) ∂volume ≤
      ENNReal.ofReal ((4 / θ) * η ^ θ) := by
  let f₁ : ℝ → ℝ≥0∞ := (Set.Ioo (-η) η).indicator fun t ↦ ENNReal.ofReal (|t| ^ (θ - 1))
  let f₂ : ℝ → ℝ≥0∞ := (Set.Ioo (c - η) (c + η)).indicator fun _ ↦ ENNReal.ofReal (η ^ (θ - 1))
  have hsplit : Set.Ioo (-η) η = Set.Ioo (-η) 0 ∪ Set.Ico 0 η := by
    ext t; simp only [Set.mem_Ioo, Set.mem_Ico, Set.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_ge t 0).elim (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h, h2⟩),
      fun h ↦ h.elim (fun a ↦ ⟨a.1, a.2.trans hη⟩)
        (fun a ↦ ⟨(neg_lt_zero.mpr hη).trans_le a.1, a.2⟩)⟩
  have hsymm : ∫⁻ t in Set.Ioo (-η) η, ENNReal.ofReal (|t| ^ (θ - 1)) ∂volume =
      ENNReal.ofReal (2 * η ^ θ / θ) := by
    rw [hsplit, Measure.restrict_union
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]) measurableSet_Ico,
      lintegral_add_measure, lintegral_Ioo_neg_abs_rpow_eq (by linarith) hη,
      lintegral_Ico_zero_abs_rpow (by linarith) hη, show θ - 1 + 1 = θ by ring,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hpt : ∀ t : ℝ, (Set.Ioo (c - η) (c + η)).indicator
      (fun t ↦ ENNReal.ofReal (|t| ^ (θ - 1))) t ≤ f₁ t + f₂ t := fun t ↦ by
    by_cases ht : t ∈ Set.Ioo (c - η) (c + η)
    · rw [Set.indicator_of_mem ht]; by_cases habs : |t| < η
      · exact le_self_add.trans' (by simp [f₁, abs_lt.mp habs])
      · push Not at habs; refine le_trans ?_ le_add_self
        dsimp only [f₂]; rw [Set.indicator_of_mem ht]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hη habs (by linarith))
    · simp [ht]
  have hmul : η ^ (θ - 1) * (2 * η) = 2 * η ^ θ := by
    have : η ^ (θ - 1) * η = η ^ θ := by
      conv_rhs => rw [show θ = (θ - 1) + 1 by ring, Real.rpow_add hη, Real.rpow_one]
    linarith
  have hf₁m : Measurable f₁ := Measurable.indicator
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.pow_const _)) measurableSet_Ioo
  rw [← lintegral_indicator measurableSet_Ioo]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hf₁m]
  dsimp [f₁, f₂]; rw [lintegral_indicator measurableSet_Ioo, hsymm,
    lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
    show c + η - (c - η) = 2 * η by ring, ← ENNReal.ofReal_mul (Real.rpow_nonneg hη.le _), hmul,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 2 ≤ 2 / θ := by rw [le_div_iff₀ hθ]; nlinarith
  calc 2 * η ^ θ / θ + 2 * η ^ θ ≤ 2 * η ^ θ / θ + (2 / θ) * η ^ θ := by gcongr
    _ = (4 / θ) * η ^ θ := by ring

private lemma prod_erase_idx1_cellInterval {d : ℕ} (hd : 2 ≤ d) (sgn : Bool) (n : ℕ) :
    ∏ i ∈ Finset.univ.erase (idx1 hd), volume (cellInterval hd sgn n i) =
      ENNReal.ofReal (aSeq n) := by
  rw [Finset.prod_eq_single (idx0 hd)]
  · cases sgn <;> simp only [cellInterval, ↓reduceIte, Bool.false_eq_true, Real.volume_Ioo] <;>
      congr 1 <;> ring
  · intro i hi hne
    simp only [cellInterval, hne, Finset.ne_of_mem_erase hi, ↓reduceIte, Real.volume_Ioo]; norm_num
  · intro hm; exact absurd (Finset.mem_erase.mpr ⟨idx0_ne_idx1 hd, Finset.mem_univ _⟩) hm

private lemma baseRho_cellSlice_eq {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (sgn : Bool) (n : ℕ)
    {I1 : Set ℝ} (hI1_m : MeasurableSet I1)
    (hI1_sub : I1 ⊆ Set.Ioo (-(hSeq n / 2)) (hSeq n / 2))
    (c p v : ℝ) (hc : 0 ≤ c) (hp0 : p = 0 ∨ p = 1)
    (hI1_int : ∫⁻ t in I1, ENNReal.ofReal (|t| ^ (θ - 1 + p)) ∂volume = ENNReal.ofReal v) :
    ∫⁻ x in cellSet hd sgn n ∩ {x : Euc d | x (idx1 hd) ∈ I1},
        ENNReal.ofReal (c * |x (idx1 hd)| ^ p) ∂(baseRho hd θ) =
      ENNReal.ofReal ((normConst θ)⁻¹ * c * aSeq n * v) := by
  have hBm : MeasurableSet (cellSet hd sgn n ∩ {x : Euc d | x (idx1 hd) ∈ I1}) :=
    (measurableSet_cellSet hd sgn n).inter
      (hI1_m.preimage (PiLp.continuous_apply 2 _ (idx1 hd)).measurable)
  have hBsub : cellSet hd sgn n ∩ {x : Euc d | x (idx1 hd) ∈ I1} ⊆ cellUnion hd := fun _ hx ↦
    Set.mem_iUnion.mpr ⟨n, by cases sgn <;> [exact Or.inr hx.1; exact Or.inl hx.1]⟩
  rw [baseRho, setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop) hBm,
    Measure.restrict_restrict hBm, Set.inter_eq_left.mpr hBsub]
  have hfun : ∀ x : Euc d, ((fun x : Euc d ↦ ENNReal.ofReal ((normConst θ)⁻¹ * |x (idx1 hd)| ^
      (θ - 1))) * fun x : Euc d ↦ ENNReal.ofReal (c * |x (idx1 hd)| ^ p)) x =
      ENNReal.ofReal ((normConst θ)⁻¹ * c * |x (idx1 hd)| ^ (θ - 1 + p)) := fun x ↦ by
    change ENNReal.ofReal _ * ENNReal.ofReal _ = _
    rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (normConst_pos hθ).le)
      (Real.rpow_nonneg (abs_nonneg _) _))]
    congr 1; rcases hp0 with rfl | rfl
    · simp only [add_zero, Real.rpow_zero, mul_one]; ring
    · by_cases hx1 : x (idx1 hd) = 0
      · simp [hx1, hθ.ne']
      · rw [mul_assoc, mul_left_comm (|x (idx1 hd)| ^ (θ - 1)), ← mul_assoc,
          ← Real.rpow_add (abs_pos.mpr hx1)]
  let A : Fin d → Set ℝ := fun i ↦ if i = idx1 hd then I1 else cellInterval hd sgn n i
  have hA_m : ∀ i, MeasurableSet (A i) := fun i ↦ by
    dsimp [A]; split_ifs <;> [exact hI1_m; exact measurableSet_cellInterval hd sgn n i]
  have hset : cellSet hd sgn n ∩ {x : Euc d | x (idx1 hd) ∈ I1} = {x | ∀ i, x i ∈ A i} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, cellSet, A]; constructor
    · rintro ⟨hx, hx1⟩ i; by_cases hi : i = idx1 hd <;> simp [hi, hx1, hx i]
    · intro hx; refine ⟨fun i ↦ ?_, by simpa using hx (idx1 hd)⟩
      by_cases hi : i = idx1 hd
      · subst hi; simp only [cellInterval, (idx0_ne_idx1 hd).symm, ↓reduceIte]
        exact hI1_sub (by simpa using hx (idx1 hd))
      · simpa [hi] using hx i
  have hprod : ∏ i ∈ Finset.univ.erase (idx1 hd), volume (A i) = ENNReal.ofReal (aSeq n) :=
    (Finset.prod_congr rfl fun i hi ↦ show volume (A i) = volume (cellInterval hd sgn n i) by
      simp [A, Finset.ne_of_mem_erase hi]).trans (prod_erase_idx1_cellInterval hd sgn n)
  rw [lintegral_congr hfun, hset,
    lintegral_box_abs_rpow_pow hd ((normConst θ)⁻¹ * c) (θ - 1 + p) hA_m, hprod,
    show A (idx1 hd) = I1 by simp [A]]
  simp_rw [show (fun t : ℝ ↦ ENNReal.ofReal ((normConst θ)⁻¹ * c * |t| ^ (θ - 1 + p))) =
      fun t ↦ ENNReal.ofReal ((normConst θ)⁻¹ * c) * ENNReal.ofReal (|t| ^ (θ - 1 + p)) from
    funext fun _ ↦ ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (normConst_pos hθ).le) hc)]
  rw [lintegral_const_mul _
      (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (|t| ^ (θ - 1 + p))),
    hI1_int, mul_right_comm,
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (normConst_pos hθ).le) hc),
    ← ENNReal.ofReal_mul (by positivity [normConst_pos hθ, aSeq_pos n])]

/-- Exact mass $\sigma_n / 2$ of the upper ($x_1 \ge 0$) or lower ($x_1 < 0$) half of `cellSet`. -/
theorem baseRho_cellHalf {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (sgn upper : Bool) (n : ℕ) :
    baseRho hd θ (cellSet hd sgn n ∩
        {x : Euc d | if upper then 0 ≤ x (idx1 hd) else x (idx1 hd) < 0}) =
      ENNReal.ofReal (sigmaSeq θ n / 2) := by
  let I1 : Set ℝ := if upper then Set.Ico 0 (hSeq n / 2) else Set.Ioo (-(hSeq n / 2)) 0
  have hint : ∫⁻ t in I1, ENNReal.ofReal (|t| ^ (θ - 1 + 0)) ∂volume =
      ENNReal.ofReal ((2 : ℝ) ^ (-θ) * hSeq n ^ θ / θ) := by
    simp only [add_zero]; cases upper <;> simp only [I1, Bool.false_eq_true, ↓reduceIte]
    · rw [lintegral_Ioo_neg_abs_rpow_eq (by linarith) (half_pos (hSeq_pos n)),
        show θ - 1 + 1 = θ by ring, Real.div_rpow (hSeq_pos n).le zero_le_two,
        Real.rpow_neg two_pos.le]; congr 1; ring
    · rw [lintegral_Ico_zero_abs_rpow (by linarith) (half_pos (hSeq_pos n)),
        show θ - 1 + 1 = θ by ring, Real.div_rpow (hSeq_pos n).le zero_le_two,
        Real.rpow_neg two_pos.le]; congr 1; ring
  have hinter : cellSet hd sgn n ∩
        {x : Euc d | if upper then 0 ≤ x (idx1 hd) else x (idx1 hd) < 0} =
      cellSet hd sgn n ∩ {x : Euc d | x (idx1 hd) ∈ I1} := by
    ext x; cases upper <;> simp only [I1, Bool.false_eq_true, ↓reduceIte, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Ico]
    · exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by simpa [cellInterval, (idx0_ne_idx1 hd).symm] using
        (hx (idx1 hd)).1, h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h.2⟩⟩
    · exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h, by simpa [cellInterval, (idx0_ne_idx1 hd).symm] using
        (hx (idx1 hd)).2⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h.1⟩⟩
  have h1 := baseRho_cellSlice_eq hd hθ sgn n
    (by cases upper <;> simp [I1, measurableSet_Ioo, measurableSet_Ico])
    (by cases upper <;> simp only [I1, Bool.false_eq_true, ↓reduceIte]
        · exact fun _ ht ↦ ⟨ht.1, ht.2.trans (half_pos (hSeq_pos n))⟩
        · exact fun _ ht ↦ ⟨(neg_lt_zero.mpr (half_pos (hSeq_pos n))).trans_le ht.1, ht.2⟩)
    1 0 _ zero_le_one (Or.inl rfl) hint
  simp only [Real.rpow_zero, mul_one, ENNReal.ofReal_one] at h1
  rw [hinter, ← setLIntegral_one, h1]; congr 1
  have hpow : (2 : ℝ) ^ (-θ) = 2 ^ (-1 : ℝ) * 2 ^ (1 - θ) := by
    rw [← Real.rpow_add two_pos]; ring_nf
  rw [hpow, Real.rpow_neg_one, ← normConst_inv_mul_eq_sigmaSeq hθ n]; ring

/-- Exact mass `baseRho hd θ (cellSet hd sgn n) = ENNReal.ofReal (sigmaSeq θ n)`. -/
theorem baseRho_cellSet {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (sgn : Bool) (n : ℕ) :
    baseRho hd θ (cellSet hd sgn n) = ENNReal.ofReal (sigmaSeq θ n) := by
  have hsplit : cellSet hd sgn n = (cellSet hd sgn n ∩ {x : Euc d | 0 ≤ x (idx1 hd)}) ∪
      (cellSet hd sgn n ∩ {x : Euc d | x (idx1 hd) < 0}) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rcases le_or_gt 0 (x (idx1 hd)) with h | h <;> tauto
  have hdj : Disjoint (cellSet hd sgn n ∩ {x : Euc d | 0 ≤ x (idx1 hd)})
      (cellSet hd sgn n ∩ {x : Euc d | x (idx1 hd) < 0}) := Set.disjoint_left.mpr fun _ h1 h2 ↦
    not_le.mpr (Set.mem_ofPred_eq.mp h2.2) (Set.mem_ofPred_eq.mp h1.2)
  have hm : MeasurableSet (cellSet hd sgn n ∩ {x : Euc d | x (idx1 hd) < 0}) :=
    (measurableSet_cellSet hd sgn n).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ (idx1 hd)) continuous_const).measurableSet
  have hb1 := baseRho_cellHalf hd hθ sgn true n; have hb2 := baseRho_cellHalf hd hθ sgn false n
  simp only [↓reduceIte, Bool.false_eq_true] at hb1 hb2
  rw [hsplit, measure_union hdj hm, hb1, hb2,
    ← ENNReal.ofReal_add (by positivity [sigmaSeq_pos hθ n]) (by positivity [sigmaSeq_pos hθ n])]
  congr 1; ring

/-- Nullity of the complement of `cellUnion hd` under `baseRho hd θ`. -/
theorem baseRho_cellUnion_compl {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) :
    baseRho hd θ (cellUnion hd)ᶜ = 0 := by
  rw [baseRho, withDensity_apply _ (measurableSet_cellUnion hd).compl,
    Measure.restrict_restrict (measurableSet_cellUnion hd).compl,
    Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

/-- `baseRho hd θ` is a probability measure supported on `Metric.closedBall 0 (baseRadius d)`. -/
theorem isSupportedProbOn_baseRho {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) :
    IsSupportedProbOn (Metric.closedBall 0 (baseRadius d)) (baseRho hd θ) := by
  have huniv_u : baseRho hd θ (cellUnion hd) = 1 := by
    rw [cellUnion, measure_iUnion (fun _ _ hne ↦ cellPair_disjoint hd hne)
        (measurableSet_cellPair hd)]
    simp_rw [fun n ↦ show baseRho hd θ (cellPair hd n) = ENNReal.ofReal (2 * sigmaSeq θ n) by
      rw [cellPair, measure_union (cellSet_disjoint_sgn hd n) (measurableSet_cellSet hd false n),
        baseRho_cellSet hd hθ true n, baseRho_cellSet hd hθ false n,
        ← ENNReal.ofReal_add (sigmaSeq_pos hθ n).le (sigmaSeq_pos hθ n).le, two_mul]]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg zero_le_two (sigmaSeq_pos hθ n).le)
        (summable_two_mul_sigmaSeq hθ), tsum_two_mul_sigmaSeq hθ, ENNReal.ofReal_one]
  have huniv : baseRho hd θ Set.univ = 1 := by
    rw [← Set.union_compl_self (cellUnion hd),
      measure_union disjoint_compl_right (measurableSet_cellUnion hd).compl,
      huniv_u, baseRho_cellUnion_compl hd θ, add_zero]
  exact isSupportedProbOn_iff.mpr ⟨⟨huniv⟩,
    measure_mono_null (Set.compl_subset_compl.mpr (cellUnion_subset_closedBall hd))
      (baseRho_cellUnion_compl hd θ)⟩

/-- `baseRho hd θ` satisfies the upper Ahlfors regularity condition $A(M, \theta)$. -/
theorem isUpperAhlforsMeasure_baseRho {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    IsUpperAhlforsMeasure ((normConst θ)⁻¹ * (4 / θ) * 2 ^ (d - 1)) θ (baseRho hd θ) := by
  have hsupp := isSupportedProbOn_baseRho hd hθ; have hnc := (normConst_pos hθ).le
  have hM_pos : 0 < (normConst θ)⁻¹ * (4 / θ) * 2 ^ (d - 1) := by
    have := normConst_pos hθ; positivity
  refine isUpperAhlforsMeasure_iff.mpr ⟨hsupp.isProbabilityMeasure,
    hsupp.hasFiniteMoment Metric.isBounded_closedBall 2, hM_pos, hθ, hθ1, fun x η hη ↦ ?_⟩
  let A : Fin d → Set ℝ := fun i ↦ Set.Ioo (x i - η) (x i + η)
  let B : Set (Euc d) := {z | ∀ i, z i ∈ A i}
  have hBm : MeasurableSet B := measurableSet_euc_box fun _ ↦ measurableSet_Ioo
  have hsub : Metric.ball x η ⊆ B := fun z hz i ↦ by
    have hi := (PiLp.norm_apply_le (z - x) i).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    rw [Real.norm_eq_abs, PiLp.sub_apply] at hi
    exact ⟨by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2]⟩
  have hprod : ∏ i ∈ Finset.univ.erase (idx1 hd), volume (A i) =
      ENNReal.ofReal (2 ^ (d - 1) * η ^ ((d : ℝ) - 1)) := by
    simp_rw [fun i ↦ show volume (A i) = ENNReal.ofReal (2 * η) by
      dsimp [A]; rw [Real.volume_Ioo]; congr 1; ring]
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      ← ENNReal.ofReal_pow (by positivity), mul_pow,
      show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; simp,
      Real.rpow_natCast]
  calc baseRho hd θ (Metric.ball x η)
    _ ≤ baseRho hd θ B := measure_mono hsub
    _ ≤ ∫⁻ z in B, ENNReal.ofReal ((normConst θ)⁻¹ * |z (idx1 hd)| ^ (θ - 1)) ∂volume := by
        rw [baseRho, withDensity_apply _ hBm, Measure.restrict_restrict hBm]
        exact lintegral_mono' (Measure.restrict_mono Set.inter_subset_left le_rfl) le_rfl
    _ = (∫⁻ t in A (idx1 hd), ENNReal.ofReal ((normConst θ)⁻¹ * |t| ^ (θ - 1)) ∂volume) *
          ∏ i ∈ Finset.univ.erase (idx1 hd), volume (A i) :=
        lintegral_box_abs_rpow_pow hd (normConst θ)⁻¹ (θ - 1) fun _ ↦ measurableSet_Ioo
    _ ≤ (ENNReal.ofReal (normConst θ)⁻¹ * ENNReal.ofReal ((4 / θ) * η ^ θ)) *
          ENNReal.ofReal (2 ^ (d - 1) * η ^ ((d : ℝ) - 1)) := by
        rw [hprod]
        simp_rw [show (fun t : ℝ ↦ ENNReal.ofReal ((normConst θ)⁻¹ * |t| ^ (θ - 1))) =
            fun t ↦ ENNReal.ofReal (normConst θ)⁻¹ * ENNReal.ofReal (|t| ^ (θ - 1)) from
          funext fun _ ↦ ENNReal.ofReal_mul (inv_nonneg.mpr hnc)]
        rw [lintegral_const_mul (ENNReal.ofReal (normConst θ)⁻¹)
          (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (|t| ^ (θ - 1)))]
        gcongr; exact lintegral_Ioo_shift_abs_rpow_le hθ hθ1 (x (idx1 hd)) hη
    _ = ENNReal.ofReal ((normConst θ)⁻¹ * (4 / θ) * 2 ^ (d - 1) * η ^ ((d : ℝ) - 1 + θ)) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hnc),
          ← ENNReal.ofReal_mul (by positivity [normConst_pos hθ]), Real.rpow_add hη]
        congr 1; ring

/-! ### 3. Target Measures, Optimal Maps, and Voronoi Subdifferential Optimality -/

private def twoCoordVec {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) : Euc d :=
  a • EuclideanSpace.single (idx0 hd) (1 : ℝ) + b • EuclideanSpace.single (idx1 hd) (1 : ℝ)

private lemma twoCoordVec_apply {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) :
    twoCoordVec hd a b (idx0 hd) = a ∧ twoCoordVec hd a b (idx1 hd) = b ∧
      (∀ i, i ≠ idx0 hd → i ≠ idx1 hd → twoCoordVec hd a b i = 0) :=
  ⟨by simp [twoCoordVec, (idx0_ne_idx1 hd).symm], by simp [twoCoordVec, idx0_ne_idx1 hd],
   fun i hi0 hi1 ↦ by simp [twoCoordVec, hi0.symm, hi1.symm]⟩

private lemma twoCoordVec_mem_closedBall {d : ℕ} (hd : 2 ≤ d) {a b : ℝ}
    (ha : |a| ≤ 200 * ∑' m, aSeq m + 2) (hb : |b| ≤ 200 * ∑' m, aSeq m + 2) :
    twoCoordVec hd a b ∈ Metric.closedBall 0 (baseRadius d) := by
  refine norm_le_baseRadius_of_coord_le hd fun i ↦ ?_
  have : 0 ≤ ∑' m, aSeq m := tsum_nonneg fun m ↦ (aSeq_pos m).le
  by_cases hi0 : i = idx0 hd
  · subst hi0; rwa [(twoCoordVec_apply hd a b).1]
  · by_cases hi1 : i = idx1 hd
    · subst hi1; rwa [(twoCoordVec_apply hd a b).2.1]
    · rw [(twoCoordVec_apply hd a b).2.2 i hi0 hi1, abs_zero]; positivity

/-- Unperturbed upper target atom $y_n^+ = (c_n, a_n, 0, \dots, 0)$. -/
def yPlus {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : Euc d := twoCoordVec hd (cSeq n) (aSeq n)

/-- Unperturbed lower target atom $y_n^- = (c_n, -a_n, 0, \dots, 0)$. -/
def yMinus {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : Euc d := twoCoordVec hd (cSeq n) (-aSeq n)

/-- Perturbed upper target atom $\widehat{y}_n^+ = (c_n + h_n, a_n, 0, \dots, 0)$. -/
def yHatPlus {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : Euc d :=
  twoCoordVec hd (cSeq n + hSeq n) (aSeq n)

/-- Perturbed lower target atom $\widehat{y}_n^- = (c_n - h_n, -a_n, 0, \dots, 0)$. -/
def yHatMinus {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : Euc d :=
  twoCoordVec hd (cSeq n - hSeq n) (-aSeq n)

/-- Coordinate evaluation of `yPlus`. -/
theorem yPlus_apply {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    yPlus hd n (idx0 hd) = cSeq n ∧ yPlus hd n (idx1 hd) = aSeq n ∧
      (∀ i, i ≠ idx0 hd → i ≠ idx1 hd → yPlus hd n i = 0) := twoCoordVec_apply hd _ _

/-- Coordinate evaluation of `yMinus`. -/
theorem yMinus_apply {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    yMinus hd n (idx0 hd) = cSeq n ∧ yMinus hd n (idx1 hd) = -aSeq n ∧
      (∀ i, i ≠ idx0 hd → i ≠ idx1 hd → yMinus hd n i = 0) := twoCoordVec_apply hd _ _

/-- Coordinate evaluation of `yHatPlus`. -/
theorem yHatPlus_apply {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    yHatPlus hd n (idx0 hd) = cSeq n + hSeq n ∧ yHatPlus hd n (idx1 hd) = aSeq n ∧
      (∀ i, i ≠ idx0 hd → i ≠ idx1 hd → yHatPlus hd n i = 0) := twoCoordVec_apply hd _ _

/-- Coordinate evaluation of `yHatMinus`. -/
theorem yHatMinus_apply {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    yHatMinus hd n (idx0 hd) = cSeq n - hSeq n ∧ yHatMinus hd n (idx1 hd) = -aSeq n ∧
      (∀ i, i ≠ idx0 hd → i ≠ idx1 hd → yHatMinus hd n i = 0) := twoCoordVec_apply hd _ _

private lemma target_mem_closedBall {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    yPlus hd n ∈ Metric.closedBall 0 (baseRadius d) ∧
    yMinus hd n ∈ Metric.closedBall 0 (baseRadius d) ∧
    yHatPlus hd n ∈ Metric.closedBall 0 (baseRadius d) ∧
    yHatMinus hd n ∈ Metric.closedBall 0 (baseRadius d) := by
  have hc := cSeq_le_sum n; have hc0 := cSeq_nonneg n; have ha := aSeq_le_one n
  have ha0 := (aSeq_pos n).le; have hh := hSeq_le_one n; have hh0 := (hSeq_pos n).le
  refine ⟨twoCoordVec_mem_closedBall hd (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩),
    twoCoordVec_mem_closedBall hd (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩),
    twoCoordVec_mem_closedBall hd (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩),
    twoCoordVec_mem_closedBall hd (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)⟩

/-- Unperturbed target measure $\mu_0 = \sum_j \sigma_j (\delta_{y_j^+} + \delta_{y_j^-})$. -/
def baseMuZero {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) : Measure (Euc d) :=
  Measure.sum fun j : ℕ ↦
    ENNReal.ofReal (sigmaSeq θ j) • (Measure.dirac (yPlus hd j) + Measure.dirac (yMinus hd j))

private def overrideMu {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) (n : ℕ) (u v : Euc d) : Measure (Euc d) :=
  Measure.sum fun j : ℕ ↦ ENNReal.ofReal (sigmaSeq θ j) •
    if j = n then Measure.dirac u + Measure.dirac v
    else Measure.dirac (yPlus hd j) + Measure.dirac (yMinus hd j)

/-- Perturbed target measure $\mu_n$ moving $(y_n^+, y_n^-)$ to $(\widehat{y}_n^+,
\widehat{y}_n^-)$. -/
def baseMuPert {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) (n : ℕ) : Measure (Euc d) :=
  overrideMu hd θ n (yHatPlus hd n) (yHatMinus hd n)

private lemma isSupportedProbOn_overrideMu {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (n : ℕ)
    {u v : Euc d} (hu : u ∈ Metric.closedBall 0 (baseRadius d))
    (hv : v ∈ Metric.closedBall 0 (baseRadius d)) :
    IsSupportedProbOn (Metric.closedBall 0 (baseRadius d)) (overrideMu hd θ n u v) := by
  let u' : ℕ → Euc d := fun j ↦ if j = n then u else yPlus hd j
  let v' : ℕ → Euc d := fun j ↦ if j = n then v else yMinus hd j
  have heq : overrideMu hd θ n u v = Measure.sum fun j : ℕ ↦
      ENNReal.ofReal (sigmaSeq θ j) • (Measure.dirac (u' j) + Measure.dirac (v' j)) :=
    congrArg Measure.sum (funext fun j ↦ by by_cases h : j = n <;> simp [u', v', h])
  have huniv : (overrideMu hd θ n u v) Set.univ = 1 := by
    rw [heq, Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [fun j ↦ show (ENNReal.ofReal (sigmaSeq θ j) •
        (Measure.dirac (u' j) + Measure.dirac (v' j))) Set.univ =
        ENNReal.ofReal (2 * sigmaSeq θ j) by
      simp [two_mul, ENNReal.ofReal_add (sigmaSeq_pos hθ j).le (sigmaSeq_pos hθ j).le]]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg zero_le_two (sigmaSeq_pos hθ j).le)
      (summable_two_mul_sigmaSeq hθ), tsum_two_mul_sigmaSeq hθ, ENNReal.ofReal_one]
  refine isSupportedProbOn_iff.mpr ⟨⟨huniv⟩, ?_⟩
  rw [heq, Measure.sum_apply _ measurableSet_closedBall.compl, tsum_eq_zero_iff]; intro j
  have hu' : u' j ∈ Metric.closedBall 0 (baseRadius d) := by
    dsimp [u']; split_ifs <;> [exact hu; exact (target_mem_closedBall hd j).1]
  have hv' : v' j ∈ Metric.closedBall 0 (baseRadius d) := by
    dsimp [v']; split_ifs <;> [exact hv; exact (target_mem_closedBall hd j).2.1]
  simp [Measure.dirac_apply' _ measurableSet_closedBall.compl, hu', hv']

/-- `baseMuZero hd θ` is a probability measure supported on `Metric.closedBall 0 (baseRadius d)`. -/
theorem isSupportedProbOn_baseMuZero {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) :
    IsSupportedProbOn (Metric.closedBall 0 (baseRadius d)) (baseMuZero hd θ) := by
  have h := isSupportedProbOn_overrideMu hd hθ 0
    (target_mem_closedBall hd 0).1 (target_mem_closedBall hd 0).2.1
  rwa [show overrideMu hd θ 0 (yPlus hd 0) (yMinus hd 0) = baseMuZero hd θ from
    congrArg Measure.sum (funext fun j ↦ by by_cases h0 : j = 0 <;> simp [h0])] at h

/-- `baseMuPert hd θ n` is supported on `Metric.closedBall 0 (baseRadius d)`. -/
theorem isSupportedProbOn_baseMuPert {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    IsSupportedProbOn (Metric.closedBall 0 (baseRadius d)) (baseMuPert hd θ n) :=
  isSupportedProbOn_overrideMu hd hθ n
    (target_mem_closedBall hd n).2.2.1 (target_mem_closedBall hd n).2.2.2

/-- Reference optimal transport map $T_0$ from `baseRho hd θ` to `baseMuZero hd θ`. -/
def baseMapZero {d : ℕ} (hd : 2 ≤ d) (x : Euc d) : Euc d := by
  classical
  exact if h : ∃ j : ℕ, x ∈ cellPair hd j then
    if 0 ≤ x (idx1 hd) then yPlus hd h.choose else yMinus hd h.choose
  else 0

private def overrideMap {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (u v x : Euc d) : Euc d := by
  classical
  exact if x ∈ cellSet hd true n then u else if x ∈ cellSet hd false n then v else baseMapZero hd x

/-- Perturbed optimal transport map $T_n$ from `baseRho hd θ` to `baseMuPert hd θ n`. -/
def baseMapPert {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : Euc d → Euc d :=
  overrideMap hd n (yHatPlus hd n) (yHatMinus hd n)

/-- Candidate suboptimal transport map locking $R_n^+$ to $y_n^+$ and $R_n^-$ to $y_n^-$. -/
def baseSuboptMap {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : Euc d → Euc d :=
  overrideMap hd n (yPlus hd n) (yMinus hd n)

/-- Evaluation of `baseMapZero` on `cellPair hd j`. -/
theorem baseMapZero_eq_of_mem {d : ℕ} (hd : 2 ≤ d) {j : ℕ} {x : Euc d}
    (hx : x ∈ cellPair hd j) :
    baseMapZero hd x = if 0 ≤ x (idx1 hd) then yPlus hd j else yMinus hd j := by
  classical
  let P : Prop := ∃ k : ℕ, x ∈ cellPair hd k; have hex : P := ⟨j, hx⟩
  have hch : hex.choose = j := by_contra fun hne ↦
    Set.disjoint_left.mp (cellPair_disjoint hd hne) hex.choose_spec hx
  change (if h : P then _ else 0) = _; rw [dite_eq_left_of_eq_true (eq_true hex), hch]

/-- Measurability of `baseMapZero hd`. -/
theorem measurable_baseMapZero {d : ℕ} (hd : 2 ≤ d) : Measurable (baseMapZero hd) := by
  classical
  intro s _
  have hm0 : MeasurableSet {x : Euc d | 0 ≤ x (idx1 hd)} :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (idx1 hd))).measurableSet
  have hm1 : MeasurableSet {x : Euc d | x (idx1 hd) < 0} :=
    (isOpen_lt (PiLp.continuous_apply 2 _ (idx1 hd)) continuous_const).measurableSet
  have hp : ∀ P : Prop, MeasurableSet {x : Euc d | P} := fun P ↦ by by_cases h : P <;> simp [h]
  have hpre : baseMapZero hd ⁻¹' s = (⋃ j : ℕ,
      (cellPair hd j ∩ {x : Euc d | 0 ≤ x (idx1 hd)} ∩ {x | yPlus hd j ∈ s}) ∪
      (cellPair hd j ∩ {x : Euc d | x (idx1 hd) < 0} ∩ {x | yMinus hd j ∈ s})) ∪
      ((cellUnion hd)ᶜ ∩ {x | (0 : Euc d) ∈ s}) := by
    ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    by_cases hx : ∃ j : ℕ, x ∈ cellPair hd j
    · obtain ⟨j, hj⟩ := hx
      have hdj : ∀ k, x ∈ cellPair hd k → k = j := fun k hk ↦ by_contra fun hne ↦
        Set.disjoint_left.mp (cellPair_disjoint hd hne) hk hj
      rw [baseMapZero_eq_of_mem hd hj]; constructor
      · intro hm; left; refine ⟨j, ?_⟩
        by_cases h1 : 0 ≤ x (idx1 hd)
        · exact Or.inl ⟨⟨hj, h1⟩, by simpa [h1] using hm⟩
        · exact Or.inr ⟨⟨hj, lt_of_not_ge h1⟩, by simpa [h1] using hm⟩
      · rintro (⟨k, ⟨⟨hk, h1⟩, hy⟩ | ⟨⟨hk, h1⟩, hy⟩⟩ | ⟨hc, _⟩)
        · obtain rfl := hdj k hk; simp [h1, hy]
        · obtain rfl := hdj k hk; simp [h1.not_ge, hy]
        · exact absurd (Set.mem_iUnion.mpr ⟨j, hj⟩) hc
    · have hval : baseMapZero hd x = 0 := by
        unfold baseMapZero; exact dite_eq_right_of_eq_false (eq_false hx)
      rw [hval]; exact ⟨fun h0 ↦ Or.inr ⟨fun hm ↦ hx (Set.mem_iUnion.mp hm), h0⟩,
        fun h ↦ h.elim (fun ⟨k, c⟩ ↦ c.elim (fun a ↦ absurd ⟨k, a.1.1⟩ hx)
          (fun a ↦ absurd ⟨k, a.1.1⟩ hx)) And.right⟩
  rw [hpre]; exact (MeasurableSet.iUnion fun j ↦ (((measurableSet_cellPair hd j).inter hm0).inter
    (hp _)).union (((measurableSet_cellPair hd j).inter hm1).inter (hp _))).union
    ((measurableSet_cellUnion hd).compl.inter (hp _))

private lemma measurable_overrideMap {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (u v : Euc d) :
    Measurable (overrideMap hd n u v) := by
  classical
  exact Measurable.ite (measurableSet_cellSet hd true n) measurable_const
    (Measurable.ite (measurableSet_cellSet hd false n) measurable_const (measurable_baseMapZero hd))

/-- Measurability of `baseMapPert hd n`. -/
theorem measurable_baseMapPert {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : Measurable (baseMapPert hd n) :=
  measurable_overrideMap hd n _ _

/-- Measurability of `baseSuboptMap hd n`. -/
theorem measurable_baseSuboptMap {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : Measurable (baseSuboptMap hd n) :=
  measurable_overrideMap hd n _ _

private lemma notMem_cellSet_of_ne {d : ℕ} (hd : 2 ≤ d) {j n : ℕ} (hjn : j ≠ n)
    {s₁ : Bool} (s₂ : Bool) {x : Euc d} (hx : x ∈ cellSet hd s₁ j) : x ∉ cellSet hd s₂ n :=
  fun hn ↦ Set.disjoint_left.mp (cellPair_disjoint hd hjn)
    (by cases s₁ <;> [exact Or.inr hx; exact Or.inl hx])
    (by cases s₂ <;> [exact Or.inr hn; exact Or.inl hn])

private lemma map_baseRho_pieces_eq {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    {T : Euc d → Euc d} (hT : Measurable T) {vpn vpm vmn vmm : ℕ → Euc d}
    (hvpn : ∀ j, ∀ x ∈ cellSet hd true j ∩ {x : Euc d | 0 ≤ x (idx1 hd)}, T x = vpn j)
    (hvpm : ∀ j, ∀ x ∈ cellSet hd true j ∩ {x : Euc d | x (idx1 hd) < 0}, T x = vpm j)
    (hvmn : ∀ j, ∀ x ∈ cellSet hd false j ∩ {x : Euc d | 0 ≤ x (idx1 hd)}, T x = vmn j)
    (hvmm : ∀ j, ∀ x ∈ cellSet hd false j ∩ {x : Euc d | x (idx1 hd) < 0}, T x = vmm j) :
    (baseRho hd θ).map T = Measure.sum fun j : ℕ ↦
      ENNReal.ofReal (sigmaSeq θ j / 2) •
        (Measure.dirac (vpn j) + Measure.dirac (vpm j) +
         Measure.dirac (vmn j) + Measure.dirac (vmm j)) := by
  classical
  ext s hs; rw [Measure.map_apply hT hs, Measure.sum_apply _ hs]
  have hcover : (baseRho hd θ) (T ⁻¹' s) = ∑' j : ℕ, (baseRho hd θ) (cellPair hd j ∩ T ⁻¹' s) := by
    rw [← measure_iUnion (fun _ _ hjk ↦ (cellPair_disjoint hd hjk).mono Set.inter_subset_left
        Set.inter_subset_left) fun j ↦ (measurableSet_cellPair hd j).inter (hs.preimage hT),
      ← Set.iUnion_inter, ← cellUnion]
    conv_lhs => rw [show T ⁻¹' s = (cellUnion hd ∩ T ⁻¹' s) ∪ (T ⁻¹' s \ cellUnion hd) by
      ext x; by_cases hx : x ∈ cellUnion hd <;> simp [hx]]
    have hdjU : Disjoint (cellUnion hd ∩ T ⁻¹' s) (T ⁻¹' s \ cellUnion hd) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
    rw [measure_union hdjU ((hs.preimage hT).diff (measurableSet_cellUnion hd)),
      measure_mono_null (fun _ (hx : _ ∈ T ⁻¹' s \ cellUnion hd) ↦ hx.2)
        (baseRho_cellUnion_compl hd θ), add_zero]
  have hev : ∀ {A : Set (Euc d)} {v : Euc d}, (∀ x ∈ A, T x = v) →
      baseRho hd θ (A ∩ T ⁻¹' s) = if v ∈ s then baseRho hd θ A else 0 := fun {A v} hAv ↦ by
    by_cases hv : v ∈ s
    · simp only [hv, ↓reduceIte]; congr 1; ext x
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by simp [hAv x hx, hv]⟩⟩
    · simp only [hv, ↓reduceIte]
      rw [show A ∩ T ⁻¹' s = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, h⟩ ↦ hv (hAv x hx ▸ h), measure_empty]
  have hsgn : ∀ (j : ℕ) (sgn : Bool) (vp vn : Euc d),
      (∀ x ∈ cellSet hd sgn j ∩ {x : Euc d | 0 ≤ x (idx1 hd)}, T x = vp) →
      (∀ x ∈ cellSet hd sgn j ∩ {x : Euc d | x (idx1 hd) < 0}, T x = vn) →
      baseRho hd θ (cellSet hd sgn j ∩ T ⁻¹' s) = ENNReal.ofReal (sigmaSeq θ j / 2) *
        ((if vp ∈ s then 1 else 0) + (if vn ∈ s then 1 else 0)) := fun j sgn vp vn h1 h2 ↦ by
    have hsub : cellSet hd sgn j = (cellSet hd sgn j ∩ {x : Euc d | 0 ≤ x (idx1 hd)}) ∪
        (cellSet hd sgn j ∩ {x : Euc d | x (idx1 hd) < 0}) := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rcases le_or_gt 0 (x (idx1 hd)) with h | h <;> tauto
    have hdj : Disjoint (cellSet hd sgn j ∩ {x : Euc d | 0 ≤ x (idx1 hd)})
        (cellSet hd sgn j ∩ {x : Euc d | x (idx1 hd) < 0}) :=
      Set.disjoint_left.mpr fun _ h1' h2' ↦
        not_le.mpr (Set.mem_ofPred_eq.mp h2'.2) (Set.mem_ofPred_eq.mp h1'.2)
    have hm1 : MeasurableSet {x : Euc d | x (idx1 hd) < 0} :=
      (isOpen_lt (PiLp.continuous_apply 2 _ (idx1 hd)) continuous_const).measurableSet
    have hb1 := baseRho_cellHalf hd hθ sgn true j; have hb2 := baseRho_cellHalf hd hθ sgn false j
    simp only [↓reduceIte, Bool.false_eq_true] at hb1 hb2
    rw [hsub, Set.union_inter_distrib_right,
      measure_union (hdj.mono Set.inter_subset_left Set.inter_subset_left)
        (((measurableSet_cellSet hd sgn j).inter hm1).inter (hs.preimage hT)),
      hev h1, hev h2, hb1, hb2]; split_ifs <;> simp [mul_add]
  rw [hcover]; refine tsum_congr fun j ↦ ?_
  rw [cellPair, Set.union_inter_distrib_right,
    measure_union ((cellSet_disjoint_sgn hd j).mono Set.inter_subset_left Set.inter_subset_left)
      ((measurableSet_cellSet hd false j).inter (hs.preimage hT)),
    hsgn j true _ _ (hvpn j) (hvpm j), hsgn j false _ _ (hvmn j) (hvmm j)]
  simp [Measure.dirac_apply, Set.indicator_apply, mul_add, add_assoc]

private lemma measure_sum_two_dirac_eq {d : ℕ} {θ : ℝ} (hθ : 0 < θ) {a b c e u v : ℕ → Euc d}
    (hsum : ∀ j, Measure.dirac (a j) + Measure.dirac (b j) +
        Measure.dirac (c j) + Measure.dirac (e j) =
      (Measure.dirac (u j) + Measure.dirac (v j)) + (Measure.dirac (u j) + Measure.dirac (v j))) :
    (Measure.sum fun j : ℕ ↦ ENNReal.ofReal (sigmaSeq θ j / 2) •
      (Measure.dirac (a j) + Measure.dirac (b j) + Measure.dirac (c j) + Measure.dirac (e j))) =
      Measure.sum fun j : ℕ ↦ ENNReal.ofReal (sigmaSeq θ j) •
        (Measure.dirac (u j) + Measure.dirac (v j)) := by
  refine congrArg Measure.sum (funext fun j ↦ ?_)
  rw [hsum j, smul_add, ← add_smul, ← ENNReal.ofReal_add (by positivity [sigmaSeq_pos hθ j])
    (by positivity [sigmaSeq_pos hθ j]), add_halves]

/-- Pushforward law `HasLaw (baseMapZero hd) (baseMuZero hd θ) (baseRho hd θ)`. -/
theorem hasLaw_baseMapZero {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) :
    HasLaw (baseMapZero hd) (baseMuZero hd θ) (baseRho hd θ) := by
  have _ := (isSupportedProbOn_baseRho hd hθ).isProbabilityMeasure
  refine ⟨(measurable_baseMapZero hd).aemeasurable, ?_⟩
  rw [map_baseRho_pieces_eq hd hθ (measurable_baseMapZero hd)
    (vpn := yPlus hd) (vpm := yMinus hd) (vmn := yPlus hd) (vmm := yMinus hd)
    (fun j x ⟨hx, h⟩ ↦ by rw [baseMapZero_eq_of_mem hd (Or.inl hx)]; simp [Set.mem_ofPred_eq.mp h])
    (fun j x ⟨hx, h⟩ ↦ by
      rw [baseMapZero_eq_of_mem hd (Or.inl hx)]; simp [(Set.mem_ofPred_eq.mp h).not_ge])
    (fun j x ⟨hx, h⟩ ↦ by rw [baseMapZero_eq_of_mem hd (Or.inr hx)]; simp [Set.mem_ofPred_eq.mp h])
    (fun j x ⟨hx, h⟩ ↦ by
      rw [baseMapZero_eq_of_mem hd (Or.inr hx)]; simp [(Set.mem_ofPred_eq.mp h).not_ge])]
  exact measure_sum_two_dirac_eq hθ (u := yPlus hd) (v := yMinus hd) fun j ↦ by abel

private lemma overrideMap_eq_of_mem {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (u v : Euc d) {j : ℕ}
    {sgn : Bool} {x : Euc d} (hx : x ∈ cellSet hd sgn j) :
    overrideMap hd n u v x =
      if j = n then (if sgn then u else v)
      else if 0 ≤ x (idx1 hd) then yPlus hd j else yMinus hd j := by
  classical
  dsimp [overrideMap]; by_cases hjn : j = n
  · subst hjn; cases sgn
    · simp [Set.disjoint_left.mp (cellSet_disjoint_sgn hd j).symm hx, hx]
    · simp [hx]
  · simp [hjn, notMem_cellSet_of_ne hd hjn true hx, notMem_cellSet_of_ne hd hjn false hx,
      baseMapZero_eq_of_mem hd (by cases sgn <;> [exact Or.inr hx; exact Or.inl hx])]

/-- Evaluation of `baseMapPert hd n` on `cellSet hd sgn j`. -/
theorem baseMapPert_eq_of_mem {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {j : ℕ} {sgn : Bool} {x : Euc d}
    (hx : x ∈ cellSet hd sgn j) :
    baseMapPert hd n x =
      if j = n then (if sgn then yHatPlus hd n else yHatMinus hd n)
      else if 0 ≤ x (idx1 hd) then yPlus hd j else yMinus hd j :=
  overrideMap_eq_of_mem hd n _ _ hx

/-- Evaluation of `baseSuboptMap hd n` on `cellSet hd sgn j`. -/
theorem baseSuboptMap_eq_of_mem {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {j : ℕ} {sgn : Bool} {x : Euc d}
    (hx : x ∈ cellSet hd sgn j) :
    baseSuboptMap hd n x =
      if j = n then (if sgn then yPlus hd n else yMinus hd n)
      else if 0 ≤ x (idx1 hd) then yPlus hd j else yMinus hd j :=
  overrideMap_eq_of_mem hd n _ _ hx
/-- Evaluation of `baseSuboptMap hd n` outside `cellPair hd n`. -/
theorem baseSuboptMap_eq_baseMapZero_of_notMem {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {x : Euc d}
    (ht : x ∉ cellSet hd true n) (hf : x ∉ cellSet hd false n) :
    baseSuboptMap hd n x = baseMapZero hd x := by
  classical
  dsimp [baseSuboptMap, overrideMap]; simp [ht, hf]

private lemma hasLaw_overrideMap {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (n : ℕ) (u v : Euc d) :
    HasLaw (overrideMap hd n u v) (overrideMu hd θ n u v) (baseRho hd θ) := by
  have _ := (isSupportedProbOn_baseRho hd hθ).isProbabilityMeasure
  refine ⟨(measurable_overrideMap hd n u v).aemeasurable, ?_⟩
  let u' := fun j ↦ if j = n then u else yPlus hd j
  let v' := fun j ↦ if j = n then v else yMinus hd j
  rw [map_baseRho_pieces_eq hd hθ (measurable_overrideMap hd n u v)
    (vpn := fun j ↦ if j = n then u else yPlus hd j)
    (vpm := fun j ↦ if j = n then u else yMinus hd j)
    (vmn := fun j ↦ if j = n then v else yPlus hd j)
    (vmm := fun j ↦ if j = n then v else yMinus hd j)
    (fun j x ⟨hx, h⟩ ↦ by
      rw [overrideMap_eq_of_mem hd n u v hx]
      by_cases k : j = n <;> simp [k, Set.mem_ofPred_eq.mp h])
    (fun j x ⟨hx, h⟩ ↦ by
      rw [overrideMap_eq_of_mem hd n u v hx]
      by_cases k : j = n <;> simp [k, (Set.mem_ofPred_eq.mp h).not_ge])
    (fun j x ⟨hx, h⟩ ↦ by
      rw [overrideMap_eq_of_mem hd n u v hx]
      by_cases k : j = n <;> simp [k, Set.mem_ofPred_eq.mp h])
    (fun j x ⟨hx, h⟩ ↦ by
      rw [overrideMap_eq_of_mem hd n u v hx]
      by_cases k : j = n <;> simp [k, (Set.mem_ofPred_eq.mp h).not_ge]),
    show overrideMu hd θ n u v = Measure.sum fun j : ℕ ↦
      ENNReal.ofReal (sigmaSeq θ j) • (Measure.dirac (u' j) + Measure.dirac (v' j)) from
      congrArg Measure.sum (funext fun j ↦ by by_cases h : j = n <;> simp [u', v', h])]
  exact measure_sum_two_dirac_eq hθ fun j ↦ by by_cases h : j = n <;> simp [u', v', h] <;> abel

/-- Pushforward law `HasLaw (baseMapPert hd n) (baseMuPert hd θ n) (baseRho hd θ)`. -/
theorem hasLaw_baseMapPert {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    HasLaw (baseMapPert hd n) (baseMuPert hd θ n) (baseRho hd θ) :=
  hasLaw_overrideMap hd hθ n (yHatPlus hd n) (yHatMinus hd n)

/-- Pushforward law `HasLaw (baseSuboptMap hd n) (baseMuZero hd θ) (baseRho hd θ)`. -/
theorem hasLaw_baseSuboptMap {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    HasLaw (baseSuboptMap hd n) (baseMuZero hd θ) (baseRho hd θ) := by
  have h := hasLaw_overrideMap hd hθ n (yPlus hd n) (yMinus hd n)
  rwa [show overrideMu hd θ n (yPlus hd n) (yMinus hd n) = baseMuZero hd θ from
    congrArg Measure.sum (funext fun j ↦ by by_cases hjn : j = n <;> simp [hjn])] at h

private lemma isQuadraticOptimalPlan_of_nearest {d : ℕ}
    {ρ ν : Measure (Euc d)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hρ2 : TauCeti.HasFiniteMoment 2 ρ) (hν2 : TauCeti.HasFiniteMoment 2 ν)
    {T : Euc d → Euc d} (hT_law : HasLaw T ν ρ) {S : Set (Euc d)} (hS_ne : S.Nonempty)
    (hnear : ∀ᵐ x ∂ρ, T x ∈ S ∧ ∀ y ∈ S, ‖x - T x‖ ^ 2 ≤ ‖x - y‖ ^ 2) :
    IsQuadraticOptimalPlan (TauCeti.graphPlan T ρ) ρ ν := by
  let φ : Euc d → ℝ := fun x ↦ sSup ((fun y : Euc d ↦ ⟪x, y⟫ - ‖y‖ ^ 2 / 2) '' S)
  have hquad : ∀ x y : Euc d, ⟪x, y⟫ - ‖y‖ ^ 2 / 2 = ‖x‖ ^ 2 / 2 - ‖x - y‖ ^ 2 / 2 :=
    fun x y ↦ by rw [norm_sub_sq_real]; ring
  have hbdd : ∀ x : Euc d, BddAbove ((fun y : Euc d ↦ ⟪x, y⟫ - ‖y‖ ^ 2 / 2) '' S) := fun x ↦
    ⟨‖x‖ ^ 2 / 2, by rintro _ ⟨y, -, rfl⟩; dsimp only; rw [hquad]; linarith [sq_nonneg ‖x - y‖]⟩
  have hsub_ae : ∀ᵐ x ∂ρ,
      T x ∈ TauCeti.subdifferential (innerₗ (Euc d)) (fun z ↦ (φ z : EReal)) x := by
    filter_upwards [hnear] with x ⟨hTxS, hTx_min⟩
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ (Euc d))]
    have hφ_eq : φ x = ⟪x, T x⟫ - ‖T x‖ ^ 2 / 2 :=
      le_antisymm (csSup_le (hS_ne.image _) fun _ ⟨y, hyS, hy⟩ ↦ by
        rw [← hy]; dsimp only; rw [hquad x y, hquad x (T x)]; linarith [hTx_min y hyS])
        (le_csSup (hbdd x) ⟨T x, hTxS, rfl⟩)
    intro x'
    have hle : ⟪x', T x⟫ - ‖T x‖ ^ 2 / 2 ≤ φ x' := le_csSup (hbdd x') ⟨T x, hTxS, rfl⟩
    rw [hφ_eq, innerₗ_apply_apply, inner_sub_left]; linarith
  have hπ := TauCeti.isCoupling_graphPlan hT_law
  rw [isQuadraticOptimalPlan_iff]
  exact hπ.isOptimalCoupling_of_ae_mem_subdifferential hρ2.memLp_id hν2.memLp_id
    (by filter_upwards [TauCeti.ae_snd_eq_graphPlan hT_law.aemeasurable,
      hπ.measurePreserving_fst.quasiMeasurePreserving.ae hsub_ae] with z hz hs; rwa [hz])

private def dist2dSq {d : ℕ} (hd : 2 ≤ d) (x y : Euc d) : ℝ :=
  (x (idx0 hd) - y (idx0 hd)) ^ 2 + (x (idx1 hd) - y (idx1 hd)) ^ 2

private lemma norm_sub_sq_eq_dist2dSq_add {d : ℕ} (hd : 2 ≤ d) (x y : Euc d)
    (hy : ∀ i, i ≠ idx0 hd → i ≠ idx1 hd → y i = 0) :
    ‖x - y‖ ^ 2 = dist2dSq hd x y +
      ∑ i ∈ (Finset.univ.erase (idx0 hd)).erase (idx1 hd), (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp_rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (idx0 hd)),
    ← Finset.add_sum_erase (Finset.univ.erase (idx0 hd)) _
      (Finset.mem_erase.mpr ⟨(idx0_ne_idx1 hd).symm, Finset.mem_univ _⟩),
    Finset.sum_congr rfl fun i hi ↦ by
      rw [hy i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1,
        sub_zero], dist2dSq]; ring

private lemma norm_sub_sq_le_of_dist2dSq_le {d : ℕ} (hd : 2 ≤ d) {x y₁ y₂ : Euc d}
    (hy₁ : ∀ i, i ≠ idx0 hd → i ≠ idx1 hd → y₁ i = 0)
    (hy₂ : ∀ i, i ≠ idx0 hd → i ≠ idx1 hd → y₂ i = 0)
    (h2d : dist2dSq hd x y₁ ≤ dist2dSq hd x y₂) : ‖x - y₁‖ ^ 2 ≤ ‖x - y₂‖ ^ 2 := by
  rw [norm_sub_sq_eq_dist2dSq_add hd x y₁ hy₁, norm_sub_sq_eq_dist2dSq_add hd x y₂ hy₂]; linarith

private lemma dist2dSq_other_gt {d : ℕ} (hd : 2 ≤ d) {j k : ℕ} (hjk : k ≠ j)
    {x y : Euc d} (hx : x ∈ cellPair hd j) (hy0 : |y (idx0 hd) - cSeq k| ≤ hSeq k) :
    (97 * aSeq j) ^ 2 ≤ dist2dSq hd x y := by
  have hbx : |x (idx0 hd) - cSeq j| ≤ 2 * aSeq j :=
    hx.elim (fun h ↦ (mem_cellSet_coord_bounds hd h).1) (fun h ↦ (mem_cellSet_coord_bounds hd h).1)
  have hc_sep : 100 * (aSeq j + aSeq k) ≤ |cSeq k - cSeq j| := by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [abs_of_neg (by linarith [cSeq_sub_ge hlt, aSeq_pos j, aSeq_pos k]), neg_sub]
      linarith [cSeq_sub_ge hlt]
    · rw [abs_of_nonneg (by linarith [cSeq_sub_ge hgt, aSeq_pos j, aSeq_pos k])]
      exact cSeq_sub_ge hgt
  have hhk : hSeq k ≤ aSeq k := by linarith [hundred_mul_hSeq_le_aSeq k, hSeq_pos k]
  have htri : |cSeq k - cSeq j| ≤
      |y (idx0 hd) - cSeq k| + |x (idx0 hd) - y (idx0 hd)| + |x (idx0 hd) - cSeq j| := by
    have h1 := abs_add_le (cSeq k - y (idx0 hd)) (y (idx0 hd) - x (idx0 hd))
    have h2 := abs_add_le (cSeq k - x (idx0 hd)) (x (idx0 hd) - cSeq j)
    rw [show (cSeq k - y (idx0 hd)) + (y (idx0 hd) - x (idx0 hd)) = cSeq k - x (idx0 hd) by ring,
      abs_sub_comm (cSeq k) (y (idx0 hd)), abs_sub_comm (y (idx0 hd)) (x (idx0 hd))] at h1
    rw [show (cSeq k - x (idx0 hd)) + (x (idx0 hd) - cSeq j) = cSeq k - cSeq j by ring] at h2
    linarith
  have hdiff : 97 * aSeq j ≤ |x (idx0 hd) - y (idx0 hd)| := by linarith [aSeq_pos j, aSeq_pos k]
  have hsq : (97 * aSeq j) ^ 2 ≤ (x (idx0 hd) - y (idx0 hd)) ^ 2 := by
    rw [← sq_abs (x (idx0 hd) - y (idx0 hd))]
    nlinarith [abs_nonneg (x (idx0 hd) - y (idx0 hd)), aSeq_pos j]
  exact hsq.trans (le_add_of_nonneg_right (sq_nonneg _))

private lemma dist2dSq_twoCoordVec_le {d : ℕ} (hd : 2 ≤ d) {j : ℕ} {x : Euc d}
    (hx : x ∈ cellPair hd j) {a b : ℝ} (ha : |a - cSeq j| ≤ hSeq j) (hb : |b| ≤ aSeq j) :
    dist2dSq hd x (twoCoordVec hd a b) ≤ 13 * aSeq j ^ 2 := by
  have hb0 : |x (idx0 hd) - cSeq j| ≤ 2 * aSeq j :=
    hx.elim (fun h ↦ (mem_cellSet_coord_bounds hd h).1) (fun h ↦ (mem_cellSet_coord_bounds hd h).1)
  have hb1 : |x (idx1 hd)| < hSeq j / 2 :=
    hx.elim (fun h ↦ (mem_cellSet_coord_bounds hd h).2.1)
      (fun h ↦ (mem_cellSet_coord_bounds hd h).2.1)
  have hh : hSeq j ≤ aSeq j := by linarith [hundred_mul_hSeq_le_aSeq j, hSeq_pos j]
  have hx0 : |x (idx0 hd) - a| ≤ 3 * aSeq j :=
    (abs_sub_le (x (idx0 hd)) (cSeq j) a).trans (by rw [abs_sub_comm (cSeq j) a]; linarith)
  have hx1 : |x (idx1 hd) - b| ≤ 2 * aSeq j := (abs_sub _ _).trans (by linarith [hSeq_pos j])
  dsimp [dist2dSq]; rw [(twoCoordVec_apply hd a b).1, (twoCoordVec_apply hd a b).2.1,
    ← sq_abs (x (idx0 hd) - a), ← sq_abs (x (idx1 hd) - b)]
  nlinarith [abs_nonneg (x (idx0 hd) - a), abs_nonneg (x (idx1 hd) - b), aSeq_pos j]

private lemma dist2dSq_yBranch_le {d : ℕ} (hd : 2 ≤ d) {j : ℕ} {x : Euc d}
    (hx : x ∈ cellPair hd j) :
    dist2dSq hd x (if 0 ≤ x (idx1 hd) then yPlus hd j else yMinus hd j) ≤ 13 * aSeq j ^ 2 := by
  split_ifs
  · exact dist2dSq_twoCoordVec_le hd hx (by simp [(hSeq_pos j).le])
      (by rw [abs_of_pos (aSeq_pos j)])
  · exact dist2dSq_twoCoordVec_le hd hx (by simp [(hSeq_pos j).le])
      (by rw [abs_neg, abs_of_pos (aSeq_pos j)])

private lemma dist2dSq_le_other_of_le13 {d : ℕ} (hd : 2 ≤ d) {j k : ℕ} (hjk : k ≠ j)
    {x y y' : Euc d} (hx : x ∈ cellPair hd j) (hy : dist2dSq hd x y ≤ 13 * aSeq j ^ 2)
    (hy'0 : |y' (idx0 hd) - cSeq k| ≤ hSeq k) : dist2dSq hd x y ≤ dist2dSq hd x y' :=
  hy.trans ((by nlinarith [aSeq_pos j] : 13 * aSeq j ^ 2 ≤ (97 * aSeq j) ^ 2).trans
    (dist2dSq_other_gt hd hjk hx hy'0))

private lemma dist2dSq_base_le_cluster {d : ℕ} (hd : 2 ≤ d) {j k : ℕ} {x y : Euc d}
    (hx : x ∈ cellPair hd j) (hbd : dist2dSq hd x y ≤ 13 * aSeq j ^ 2)
    {y' : Euc d} (hy' : y' = yPlus hd k ∨ y' = yMinus hd k)
    (hsame : k = j → y = if 0 ≤ x (idx1 hd) then yPlus hd j else yMinus hd j) :
    dist2dSq hd x y ≤ dist2dSq hd x y' := by
  by_cases hkj : k = j
  · subst hkj; rw [hsame rfl]; have ha := (aSeq_pos k).le
    rcases hy' with rfl | rfl <;> split_ifs with h1 <;> dsimp [dist2dSq] <;>
      simp only [yPlus_apply, yMinus_apply]
    · exact le_rfl
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_le.mp h1).le ha]
    · nlinarith [mul_nonneg h1 ha]
    · exact le_rfl
  · refine dist2dSq_le_other_of_le13 hd hkj hx hbd ?_
    rcases hy' with rfl | rfl <;> simp [yPlus_apply, yMinus_apply, (hSeq_pos k).le]

/-- Quadratic optimality of `TauCeti.graphPlan (baseMapZero hd) (baseRho hd θ)` for
`(baseRho hd θ, baseMuZero hd θ)`. -/
theorem isQuadraticOptimalPlan_graphPlan_baseMapZero {d : ℕ} (hd : 2 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) :
    IsQuadraticOptimalPlan (TauCeti.graphPlan (baseMapZero hd) (baseRho hd θ))
      (baseRho hd θ) (baseMuZero hd θ) := by
  have hρ := isSupportedProbOn_baseRho hd hθ; have hμ := isSupportedProbOn_baseMuZero hd hθ
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  let S : Set (Euc d) := (Set.range (yPlus hd)) ∪ (Set.range (yMinus hd))
  refine isQuadraticOptimalPlan_of_nearest (hρ.hasFiniteMoment Metric.isBounded_closedBall 2)
    (hμ.hasFiniteMoment Metric.isBounded_closedBall 2) (hasLaw_baseMapZero hd hθ) (S := S)
    ⟨yPlus hd 0, Or.inl ⟨0, rfl⟩⟩ ?_
  filter_upwards [mem_ae_iff.mpr (baseRho_cellUnion_compl hd θ)] with x hx
  rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩; rw [baseMapZero_eq_of_mem hd hj]
  refine ⟨by split_ifs <;> [exact Or.inl ⟨j, rfl⟩; exact Or.inr ⟨j, rfl⟩], fun y hy ↦
    norm_sub_sq_le_of_dist2dSq_le hd (fun i hi0 hi1 ↦ by
      split_ifs; exacts [(yPlus_apply hd j).2.2 i hi0 hi1, (yMinus_apply hd j).2.2 i hi0 hi1])
      (by rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
        [exact (yPlus_apply hd k).2.2; exact (yMinus_apply hd k).2.2])
      (by rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
          exacts [dist2dSq_base_le_cluster hd hj (dist2dSq_yBranch_le hd hj) (Or.inl rfl)
              fun _ ↦ rfl,
            dist2dSq_base_le_cluster hd hj (dist2dSq_yBranch_le hd hj) (Or.inr rfl)
              fun _ ↦ rfl])⟩

/-- Quadratic optimality of `TauCeti.graphPlan (baseMapPert hd n) (baseRho hd θ)` for
`(baseRho hd θ, baseMuPert hd θ n)`. -/
theorem isQuadraticOptimalPlan_graphPlan_baseMapPert {d : ℕ} (hd : 2 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    IsQuadraticOptimalPlan (TauCeti.graphPlan (baseMapPert hd n) (baseRho hd θ))
      (baseRho hd θ) (baseMuPert hd θ n) := by
  have hρ := isSupportedProbOn_baseRho hd hθ; have hμ := isSupportedProbOn_baseMuPert hd hθ n
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  let S : Set (Euc d) :=
    {y | (∃ k ≠ n, y = yPlus hd k ∨ y = yMinus hd k) ∨ y = yHatPlus hd n ∨ y = yHatMinus hd n}
  refine isQuadraticOptimalPlan_of_nearest (hρ.hasFiniteMoment Metric.isBounded_closedBall 2)
    (hμ.hasFiniteMoment Metric.isBounded_closedBall 2) (hasLaw_baseMapPert hd hθ n) (S := S)
    ⟨yHatPlus hd n, Or.inr (Or.inl rfl)⟩ ?_
  filter_upwards [mem_ae_iff.mpr (baseRho_cellUnion_compl hd θ)] with x hx
  rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
  have htail_S : ∀ y ∈ S, ∀ i, i ≠ idx0 hd → i ≠ idx1 hd → y i = 0 := by
    rintro y (⟨k, -, rfl | rfl⟩ | rfl | rfl) i hi0 hi1 <;>
      [exact (yPlus_apply hd k).2.2 i hi0 hi1; exact (yMinus_apply hd k).2.2 i hi0 hi1;
       exact (yHatPlus_apply hd n).2.2 i hi0 hi1; exact (yHatMinus_apply hd n).2.2 i hi0 hi1]
  have hpert_ne : j ≠ n → baseMapPert hd n x =
      if 0 ≤ x (idx1 hd) then yPlus hd j else yMinus hd j := fun hjn ↦ by
    rcases hj with h | h <;> simp [baseMapPert, overrideMap_eq_of_mem hd n _ _ h, hjn]
  have hother_S : ∀ y ∈ S, y ≠ yHatPlus hd n → y ≠ yHatMinus hd n →
      dist2dSq hd x (baseMapPert hd n x) ≤ 13 * aSeq j ^ 2 →
      dist2dSq hd x (baseMapPert hd n x) ≤ dist2dSq hd x y := fun y hy hp hm hbd ↦ by
    rcases hy with ⟨k, hkn, hy'⟩ | rfl | rfl
    exacts [dist2dSq_base_le_cluster hd hj hbd hy' fun hkj ↦ hpert_ne (hkj ▸ hkn),
      absurd rfl hp, absurd rfl hm]
  by_cases hjn : j = n
  · subst hjn; obtain ⟨sgn, hxs⟩ : ∃ sgn : Bool, x ∈ cellSet hd sgn j :=
      hj.elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
    let vHat := if sgn then yHatPlus hd j else yHatMinus hd j
    have hv : baseMapPert hd j x = vHat := by
      cases sgn <;> simp [vHat, baseMapPert, overrideMap_eq_of_mem hd j _ _ hxs]
    have hmem : baseMapPert hd j x ∈ S := by
      rw [hv]; cases sgn <;> [exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)]
    have hhat : dist2dSq hd x vHat ≤
        dist2dSq hd x (if sgn then yHatMinus hd j else yHatPlus hd j) := by
      have hx0 := hxs (idx0 hd); have hx1 := abs_lt.mp (mem_cellSet_coord_bounds hd hxs).2.1
      have hhh := hSeq_pos j; have haa := aSeq_pos j
      cases sgn <;>
        simp only [vHat, ↓reduceIte, Bool.false_eq_true, cellInterval, Set.mem_Ioo] at hx0 ⊢ <;>
        dsimp [dist2dSq] <;> rw [(yHatPlus_apply hd j).1, (yHatPlus_apply hd j).2.1,
          (yHatMinus_apply hd j).1, (yHatMinus_apply hd j).2.1] <;> nlinarith
    have h2d : dist2dSq hd x vHat ≤ 13 * aSeq j ^ 2 := by
      cases sgn
      · exact dist2dSq_twoCoordVec_le hd hj
          (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (hSeq_pos j)])
          (by rw [abs_neg, abs_of_pos (aSeq_pos j)])
      · exact dist2dSq_twoCoordVec_le hd hj
          (by rw [add_sub_cancel_left, abs_of_pos (hSeq_pos j)]) (by rw [abs_of_pos (aSeq_pos j)])
    refine ⟨hmem, fun y hy ↦ norm_sub_sq_le_of_dist2dSq_le hd (htail_S _ hmem) (htail_S y hy) ?_⟩
    by_cases hp : y = yHatPlus hd j
    · subst hp; cases sgn <;> simp only [hv, vHat, ↓reduceIte, Bool.false_eq_true] at hhat ⊢
      exacts [hhat, le_rfl]
    by_cases hm : y = yHatMinus hd j
    · subst hm; cases sgn <;> simp only [hv, vHat, ↓reduceIte, Bool.false_eq_true] at hhat ⊢
      exacts [le_rfl, hhat]
    exact hother_S y hy hp hm (hv ▸ h2d)
  · have hv := hpert_ne hjn
    have hmem : baseMapPert hd n x ∈ S := by
      rw [hv]; split_ifs; exacts [Or.inl ⟨j, hjn, Or.inl rfl⟩, Or.inl ⟨j, hjn, Or.inr rfl⟩]
    have hbd : dist2dSq hd x (baseMapPert hd n x) ≤ 13 * aSeq j ^ 2 :=
      hv ▸ dist2dSq_yBranch_le hd hj
    refine ⟨hmem, fun y hy ↦ norm_sub_sq_le_of_dist2dSq_le hd (htail_S _ hmem) (htail_S y hy) ?_⟩
    by_cases hp : y = yHatPlus hd n
    · subst hp; exact dist2dSq_le_other_of_le13 hd (Ne.symm hjn) hj hbd
        (by rw [(yHatPlus_apply hd n).1, add_sub_cancel_left, abs_of_pos (hSeq_pos n)])
    by_cases hm : y = yHatMinus hd n
    · subst hm; exact dist2dSq_le_other_of_le13 hd (Ne.symm hjn) hj hbd
        (by rw [(yHatMinus_apply hd n).1, sub_sub_cancel_left, abs_neg, abs_of_pos (hSeq_pos n)])
    exact hother_S y hy hp hm hbd

/-! ### 4. Marginal $W_r$ Estimates and Suboptimality Deficit -/

/-- Strict positivity $0 < W_r(\mu_0, \mu_n)$ for $1 \le r \le \infty$. -/
theorem marginalW_baseMuZero_baseMuPert_pos {d : ℕ} (hd : 2 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) (n : ℕ) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    0 < marginalW r (baseMuZero hd θ) (baseMuPert hd θ n) := by
  have h0 := isSupportedProbOn_baseMuZero hd hθ; have hn := isSupportedProbOn_baseMuPert hd hθ n
  have _ := h0.isProbabilityMeasure; have _ := hn.isProbabilityMeasure
  have hfin := wassersteinEDist_ne_top_of_isSupportedProbOn Metric.isBounded_closedBall
    Metric.isBounded_closedBall h0 hn r
  have hne : baseMuZero hd θ ≠ baseMuPert hd θ n := fun heq ↦ by
    have hsub : ∀ j (y : Euc d), y (idx0 hd) = cSeq j → yHatPlus hd n ≠ y := fun j y hy h ↦ by
      have h0c := congrArg (fun v : Euc d ↦ v (idx0 hd)) h
      rw [(yHatPlus_apply hd n).1, hy] at h0c
      by_cases hjn : j = n
      · subst hjn; linarith [hSeq_pos j]
      · have := hundred_mul_hSeq_le_aSeq n
        rcases lt_or_gt_of_ne hjn with h1 | h1 <;>
          linarith [cSeq_sub_ge h1, hSeq_pos n, aSeq_pos j, aSeq_pos n]
    have hm0 : baseMuZero hd θ {yHatPlus hd n} = 0 := by
      rw [baseMuZero, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_zero_iff]; intro j
      simp [Measure.dirac_apply' _ (measurableSet_singleton _),
        (hsub j _ (yPlus_apply hd j).1).symm, (hsub j _ (yMinus_apply hd j).1).symm]
    have hmn : ENNReal.ofReal (sigmaSeq θ n) ≤ baseMuPert hd θ n {yHatPlus hd n} := by
      rw [baseMuPert, overrideMu, Measure.sum_apply _ (measurableSet_singleton _)]
      exact le_trans (by simp [Measure.dirac_apply' _ (measurableSet_singleton _)]) (le_tsum _ n)
    rw [← heq, hm0] at hmn; exact (ENNReal.ofReal_pos.mpr (sigmaSeq_pos hθ n)).not_ge hmn
  exact lt_of_le_of_ne (marginalW_nonneg _ _ _)
    (Ne.symm (mt (marginalW_eq_zero_iff (zero_lt_one.trans_le hr).ne' hfin).mp hne))

private lemma dist_twoCoordVec_idx0 {d : ℕ} (hd : 2 ≤ d) (a₁ a₂ b : ℝ) :
    dist (twoCoordVec hd a₁ b) (twoCoordVec hd a₂ b) = |a₁ - a₂| := by
  have hv : twoCoordVec hd a₁ b - twoCoordVec hd a₂ b =
      (a₁ - a₂) • EuclideanSpace.single (idx0 hd) (1 : ℝ) := by
    dsimp [twoCoordVec]; ext i
    simp [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply]; split_ifs <;> ring
  rw [dist_eq_norm, hv, norm_smul, Real.norm_eq_abs]; simp

/-- Upper bound on $W_r(\mu_0, \mu_n)$ for $r \in [1, \infty]$. -/
theorem marginalW_baseMuZero_baseMuPert_le {d : ℕ} (hd : 2 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) (n : ℕ) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    marginalW r (baseMuZero hd θ) (baseMuPert hd θ n) ≤
      if r = ⊤ then hSeq n else (2 * sigmaSeq θ n) ^ (1 / r.toReal) * hSeq n := by
  let π : Measure (Euc d × Euc d) := Measure.sum fun j : ℕ ↦ ENNReal.ofReal (sigmaSeq θ j) •
    if j = n then
      Measure.dirac (yPlus hd n, yHatPlus hd n) + Measure.dirac (yMinus hd n, yHatMinus hd n)
    else Measure.dirac (yPlus hd j, yPlus hd j) + Measure.dirac (yMinus hd j, yMinus hd j)
  have hπ : TauCeti.IsCoupling π (baseMuZero hd θ) (baseMuPert hd θ n) := by
    have hdir : ∀ (f : Euc d × Euc d → Euc d), Measurable f → ∀ s, MeasurableSet s →
        ∀ x, Measure.dirac x (f ⁻¹' s) = Measure.dirac (f x) s := fun f hf s hs x ↦ by
      rw [Measure.dirac_apply' _ (hs.preimage hf), Measure.dirac_apply' _ hs]
      by_cases hx : f x ∈ s <;> simp [hx]
    refine ⟨?_, ?_⟩
    · ext s hs; rw [Measure.fst, Measure.map_apply measurable_fst hs,
        Measure.sum_apply _ (hs.preimage measurable_fst), baseMuZero, Measure.sum_apply _ hs]
      exact tsum_congr fun j ↦ by
        by_cases h : j = n <;> simp [h, smul_apply, add_apply, hdir _ measurable_fst s hs]
    · ext s hs; rw [Measure.snd, Measure.map_apply measurable_snd hs,
        Measure.sum_apply _ (hs.preimage measurable_snd), baseMuPert, overrideMu,
        Measure.sum_apply _ hs]
      exact tsum_congr fun j ↦ by
        by_cases h : j = n <;> simp [h, smul_apply, add_apply, hdir _ measurable_snd s hs]
  have hdp : dist (yPlus hd n) (yHatPlus hd n) = hSeq n := by
    rw [yPlus, yHatPlus, dist_twoCoordVec_idx0, sub_add_cancel_left, abs_neg,
      abs_of_pos (hSeq_pos n)]
  have hdm : dist (yMinus hd n) (yHatMinus hd n) = hSeq n := by
    rw [yMinus, yHatMinus, dist_twoCoordVec_idx0,
      show cSeq n - (cSeq n - hSeq n) = hSeq n by ring, abs_of_pos (hSeq_pos n)]
  by_cases htop : r = ⊤
  · subst htop; simp only [↓reduceIte]
    have hae : ∀ᵐ z ∂π, edist z.1 z.2 ≤ ENNReal.ofReal (hSeq n) := by
      have hm : MeasurableSet {a : Euc d × Euc d | ¬edist a.1 a.2 ≤ ENNReal.ofReal (hSeq n)} :=
        (measurableSet_le measurable_edist measurable_const).compl
      rw [ae_iff, Measure.sum_apply _ hm, tsum_eq_zero_iff]
      intro j; by_cases h : j = n <;> simp [h, smul_apply, add_apply, edist_dist, hdp, hdm]
    rw [marginalW_def, ← ENNReal.toReal_ofReal (hSeq_pos n).le]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((TauCeti.wassersteinEDist_le hπ ⊤).trans ?_)
    rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (hae.mono fun _ hz ↦ by simpa [eNorm_eq_self] using hz)
  · simp only [htop, ↓reduceIte]; have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hrp : 0 < r.toReal := ENNReal.toReal_pos hr0 htop
    have hlint : ∫⁻ z, edist z.1 z.2 ^ r.toReal ∂π =
        ENNReal.ofReal (2 * sigmaSeq θ n * hSeq n ^ r.toReal) := by
      dsimp [π]; rw [lintegral_sum_measure]
      simp_rw [fun j ↦ show (∫⁻ z, edist z.1 z.2 ^ r.toReal ∂(ENNReal.ofReal (sigmaSeq θ j) •
          if j = n then
            Measure.dirac (yPlus hd n, yHatPlus hd n) + Measure.dirac (yMinus hd n, yHatMinus hd n)
          else Measure.dirac (yPlus hd j, yPlus hd j) + Measure.dirac (yMinus hd j, yMinus hd j))) =
          if j = n then ENNReal.ofReal (2 * sigmaSeq θ n * hSeq n ^ r.toReal) else 0 by
        rw [lintegral_smul_measure]; by_cases hjn : j = n
        · subst hjn; simp only [↓reduceIte]
          rw [lintegral_add_measure, lintegral_dirac' _ (measurable_edist.pow_const _),
            lintegral_dirac' _ (measurable_edist.pow_const _), edist_dist, hdp, edist_dist, hdm,
            smul_eq_mul, ENNReal.ofReal_rpow_of_nonneg (hSeq_pos j).le hrp.le, ← two_mul,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_mul (sigmaSeq_pos hθ j).le]; congr 1; ring
        · simp [hjn, lintegral_add_measure, hrp], tsum_ite_eq]
    have hnn : 0 ≤ (2 * sigmaSeq θ n) ^ (1 / r.toReal) * hSeq n := by
      positivity [sigmaSeq_pos hθ n, hSeq_pos n]
    rw [marginalW_def, ← ENNReal.toReal_ofReal hnn]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top ((TauCeti.wassersteinEDist_le hπ r).trans ?_)
    rw [TauCeti.eLpNorm_eq_lintegral_rpow hr0 htop measurable_edist.aemeasurable, hlint,
      ENNReal.ofReal_rpow_of_nonneg (by positivity [sigmaSeq_pos hθ n, hSeq_pos n]) (by positivity),
      Real.mul_rpow (mul_nonneg zero_le_two (sigmaSeq_pos hθ n).le)
        (Real.rpow_nonneg (hSeq_pos n).le _),
      ← Real.rpow_mul (hSeq_pos n).le, mul_one_div_cancel hrp.ne', Real.rpow_one]

private lemma coupling_integral_norm_sub_sq_eq {d : ℕ} {X Y : Set (Euc d)}
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y)
    {ρ μ : Measure (Euc d)} (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ)
    {γ : Measure (Euc d × Euc d)} (hγ : TauCeti.IsCoupling γ ρ μ) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ = (∫ x, ‖x‖ ^ 2 ∂ρ + ∫ y, ‖y‖ ^ 2 ∂μ) - 2 * ∫ z, ⟪z.1, z.2⟫ ∂γ := by
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  have _ := hγ.isProbabilityMeasure; have hsupp := hρ.prod_of_isCoupling hγ hμ
  let B := setRadius X ^ 2 + setRadius Y ^ 2 + 2 * setRadius X * setRadius Y + 1
  have hint : ∀ {f : Euc d × Euc d → ℝ}, Continuous f → (∀ z ∈ X ×ˢ Y, |f z| ≤ B) →
      Integrable f γ := fun hf hbd ↦
    Integrable.of_bound hf.aestronglyMeasurable B (hsupp.ae_mem.mono hbd)
  have _ := setRadius_nonneg X; have _ := setRadius_nonneg Y
  have h1 : Integrable (fun z : Euc d × Euc d ↦ ‖z.1‖ ^ 2) γ :=
    hint (by fun_prop) fun z ⟨hx, _⟩ ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; have := norm_le_setRadius hX hx; nlinarith [norm_nonneg z.1]
  have h2 : Integrable (fun z : Euc d × Euc d ↦ ‖z.2‖ ^ 2) γ :=
    hint (by fun_prop) fun z ⟨_, hy⟩ ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; have := norm_le_setRadius hY hy; nlinarith [norm_nonneg z.2]
  have h3 : Integrable (fun z : Euc d × Euc d ↦ 2 * ⟪z.1, z.2⟫) γ :=
    hint (by fun_prop) fun z ⟨hx, hy⟩ ↦ by
      have := abs_real_inner_le_norm z.1 z.2; have := norm_le_setRadius hX hx
      have := norm_le_setRadius hY hy; rw [abs_mul, abs_of_pos zero_lt_two]
      nlinarith [norm_nonneg z.1, norm_nonneg z.2]
  have h0 : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ =
      (∫ z, ‖z.1‖ ^ 2 ∂γ + ∫ z, ‖z.2‖ ^ 2 ∂γ) - 2 * ∫ z, ⟪z.1, z.2⟫ ∂γ := by
    have hs := integral_sub (h1.add h2) h3; have ha := integral_add h1 h2
    have hm := integral_const_mul (2 : ℝ) (fun z : Euc d × Euc d ↦ ⟪z.1, z.2⟫) (μ := γ)
    dsimp only [Pi.add_apply] at hs ha
    rw [show (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2) =
        fun z ↦ (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) - 2 * ⟪z.1, z.2⟫ from
      funext fun z ↦ by rw [norm_sub_sq_real]; ring]; linarith
  rwa [hγ.integral_comp_fst (by fun_prop : AEStronglyMeasurable (fun x : Euc d ↦ ‖x‖ ^ 2) ρ),
    hγ.integral_comp_snd (by fun_prop : AEStronglyMeasurable (fun x : Euc d ↦ ‖x‖ ^ 2) μ)] at h0

/-- Exact inner-product suboptimality deficit
$\int \langle x, y \rangle\,d(\gamma_0 - \gamma_n)$ for `baseSuboptMap hd n`. -/
theorem inner_deficit_baseSuboptMap {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    (∫ z, ⟪z.1, z.2⟫ ∂(TauCeti.graphPlan (baseMapZero hd) (baseRho hd θ))) -
        ∫ z, ⟪z.1, z.2⟫ ∂(TauCeti.graphPlan (baseSuboptMap hd n) (baseRho hd θ)) =
      (4 / (normConst θ * (1 + θ) * (2 : ℝ) ^ (1 + θ))) * aSeq n ^ 2 * hSeq n ^ (1 + θ) := by
  have hρ := isSupportedProbOn_baseRho hd hθ; have hμ := isSupportedProbOn_baseMuZero hd hθ
  have _ := hρ.isProbabilityMeasure; have _ := hμ.isProbabilityMeasure
  have hid0 := coupling_integral_norm_sub_sq_eq Metric.isBounded_closedBall
    Metric.isBounded_closedBall hρ hμ (TauCeti.isCoupling_graphPlan (hasLaw_baseMapZero hd hθ))
  have hid1 := coupling_integral_norm_sub_sq_eq Metric.isBounded_closedBall
    Metric.isBounded_closedBall hρ hμ (TauCeti.isCoupling_graphPlan (hasLaw_baseSuboptMap hd hθ n))
  have hm0 := measurable_baseMapZero hd
  have hm1 : Measurable (baseSuboptMap hd n) := measurable_baseSuboptMap hd n
  have hint_fn : ∀ {T : Euc d → Euc d}, Measurable T → HasLaw T (baseMuZero hd θ) (baseRho hd θ) →
      Integrable (fun x ↦ ‖x - T x‖ ^ 2) (baseRho hd θ) := fun {T} hT hlaw ↦ by
    refine Integrable.of_bound
      ((continuous_id.measurable.sub hT).norm.pow_const 2).aestronglyMeasurable
      ((2 * baseRadius d) ^ 2) ?_
    have hae : ∀ᵐ x ∂(baseRho hd θ), T x ∈ Metric.closedBall 0 (baseRadius d) := ae_iff.mpr
      ((Measure.map_apply hT measurableSet_closedBall.compl).symm.trans
        (hlaw.map_eq.symm ▸ hμ.measure_compl_eq_zero))
    filter_upwards [hρ.ae_mem, hae] with x hx hTx
    rw [Metric.mem_closedBall, dist_zero_right] at hx hTx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : ‖x - T x‖ ≤ 2 * baseRadius d := (norm_sub_le x (T x)).trans (by linarith)
    nlinarith [norm_nonneg (x - T x)]
  have hint0 := hint_fn hm0 (hasLaw_baseMapZero hd hθ)
  have hint1 := hint_fn hm1 (hasLaw_baseSuboptMap hd hθ n)
  let B₁ := cellSet hd true n ∩ {x : Euc d | x (idx1 hd) ∈ Set.Ioo (-(hSeq n / 2)) 0}
  let B₂ := cellSet hd false n ∩ {x : Euc d | x (idx1 hd) ∈ Set.Ico 0 (hSeq n / 2)}
  have hB1_m : MeasurableSet B₁ := (measurableSet_cellSet hd true n).inter
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ (idx1 hd)).measurable)
  have hB2_m : MeasurableSet B₂ := (measurableSet_cellSet hd false n).inter
    (measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ (idx1 hd)).measurable)
  have hpm : ∀ x : Euc d,
      ‖x - yPlus hd n‖ ^ 2 - ‖x - yMinus hd n‖ ^ 2 = -4 * aSeq n * x (idx1 hd) := fun x ↦ by
    rw [norm_sub_sq_eq_dist2dSq_add hd x _ (yPlus_apply hd n).2.2,
      norm_sub_sq_eq_dist2dSq_add hd x _ (yMinus_apply hd n).2.2]
    dsimp [dist2dSq]; rw [(yPlus_apply hd n).1, (yPlus_apply hd n).2.1,
      (yMinus_apply hd n).1, (yMinus_apply hd n).2.1]; ring
  have hdiff_eq : (fun x : Euc d ↦ ‖x - baseSuboptMap hd n x‖ ^ 2 - ‖x - baseMapZero hd x‖ ^ 2) =
      (B₁ ∪ B₂).indicator (fun x ↦ 4 * aSeq n * |x (idx1 hd)|) := by
    ext x; by_cases ht : x ∈ cellSet hd true n
    · have hnf : x ∉ cellSet hd false n := Set.disjoint_left.mp (cellSet_disjoint_sgn hd n) ht
      have hsub : baseSuboptMap hd n x = yPlus hd n := by
        simp [baseSuboptMap_eq_of_mem hd n ht]
      have hz := baseMapZero_eq_of_mem hd (Or.inl ht)
      have hb := abs_lt.mp (mem_cellSet_coord_bounds hd ht).2.1
      by_cases hx1 : 0 ≤ x (idx1 hd)
      · rw [hsub, hz]; simp only [hx1, ↓reduceIte, sub_self]
        rw [Set.indicator_of_notMem (by rintro (h | h); exacts [not_le.mpr h.2.2 hx1, hnf h.1])]
      · have hlt : x (idx1 hd) < 0 := lt_of_not_ge hx1; rw [hsub, hz]; simp only [hx1, ↓reduceIte]
        rw [Set.indicator_of_mem (Or.inl ⟨ht, hb.1, hlt⟩ : x ∈ B₁ ∪ B₂), hpm x, abs_of_neg hlt]
        ring
    · by_cases hf : x ∈ cellSet hd false n
      · have hsub : baseSuboptMap hd n x = yMinus hd n := by
          simp [baseSuboptMap_eq_of_mem hd n hf]
        have hz := baseMapZero_eq_of_mem hd (Or.inr hf)
        have hb := abs_lt.mp (mem_cellSet_coord_bounds hd hf).2.1
        by_cases hx1 : 0 ≤ x (idx1 hd)
        · rw [hsub, hz]; simp only [hx1, ↓reduceIte]
          rw [Set.indicator_of_mem (Or.inr ⟨hf, hx1, hb.2⟩ : x ∈ B₁ ∪ B₂),
            show ‖x - yMinus hd n‖ ^ 2 - ‖x - yPlus hd n‖ ^ 2 =
              -(‖x - yPlus hd n‖ ^ 2 - ‖x - yMinus hd n‖ ^ 2) by ring, hpm x, abs_of_nonneg hx1]
          ring
        · rw [hsub, hz]; simp only [hx1, ↓reduceIte, sub_self]
          rw [Set.indicator_of_notMem (by rintro (h | h); exacts [ht h.1, hx1 h.2.1])]
      · have hsub := baseSuboptMap_eq_baseMapZero_of_notMem hd n ht hf
        rw [hsub, sub_self, Set.indicator_of_notMem (by rintro (h | h); exacts [ht h.1, hf h.1])]
  have hB_int : ∀ (sgn : Bool) {J : Set ℝ}, MeasurableSet J →
      J ⊆ Set.Ioo (-(hSeq n / 2)) (hSeq n / 2) →
      ∫⁻ t in J, ENNReal.ofReal (|t| ^ θ) ∂volume =
        ENNReal.ofReal ((hSeq n / 2) ^ (1 + θ) / (1 + θ)) →
      ∫⁻ x in cellSet hd sgn n ∩ {x : Euc d | x (idx1 hd) ∈ J},
          ENNReal.ofReal (4 * aSeq n * |x (idx1 hd)|) ∂(baseRho hd θ) =
        ENNReal.ofReal (4 / (normConst θ * (1 + θ) * (2 : ℝ) ^ (1 + θ)) *
          aSeq n ^ 2 * hSeq n ^ (1 + θ)) := fun sgn J hJm hJsub hJint ↦ by
    have h1 := baseRho_cellSlice_eq hd hθ sgn n hJm hJsub (4 * aSeq n) 1 _
      (by positivity [aSeq_pos n]) (Or.inr rfl) (by rwa [show θ - 1 + 1 = θ by ring])
    simp only [Real.rpow_one] at h1; rw [h1]; congr 1
    rw [Real.div_rpow (hSeq_pos n).le zero_le_two]
    field_simp [(normConst_pos hθ).ne', (by linarith : 1 + θ ≠ 0),
      (Real.rpow_pos_of_pos two_pos (1 + θ)).ne']
  have hl1 := hB_int true measurableSet_Ioo (fun _ ht ↦ ⟨ht.1, ht.2.trans (half_pos (hSeq_pos n))⟩)
    (by rw [lintegral_Ioo_neg_abs_rpow_eq (by linarith) (half_pos (hSeq_pos n)),
      show θ + 1 = 1 + θ by ring])
  have hl2 := hB_int false measurableSet_Ico
    (fun _ ht ↦ ⟨(neg_lt_zero.mpr (half_pos (hSeq_pos n))).trans_le ht.1, ht.2⟩)
    (by rw [lintegral_Ico_zero_abs_rpow (by linarith) (half_pos (hSeq_pos n)),
      show θ + 1 = 1 + θ by ring])
  have hgp0 : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(TauCeti.graphPlan (baseMapZero hd) (baseRho hd θ)) =
      ∫ x, ‖x - baseMapZero hd x‖ ^ 2 ∂(baseRho hd θ) :=
    TauCeti.integral_graphPlan hm0.aemeasurable (by fun_prop)
  have hgp1 : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(TauCeti.graphPlan (baseSuboptMap hd n) (baseRho hd θ)) =
      ∫ x, ‖x - baseSuboptMap hd n x‖ ^ 2 ∂(baseRho hd θ) :=
    TauCeti.integral_graphPlan hm1.aemeasurable (by fun_prop)
  have hnn_diff : ∀ x, 0 ≤ ‖x - baseSuboptMap hd n x‖ ^ 2 - ‖x - baseMapZero hd x‖ ^ 2 := fun x ↦ by
    rw [congrFun hdiff_eq x]
    exact Set.indicator_nonneg (fun (_ : Euc d) _ ↦ by positivity [aSeq_pos n]) x
  have hofReal_int :
      ENNReal.ofReal (∫ x, (‖x - baseSuboptMap hd n x‖ ^ 2 - ‖x - baseMapZero hd x‖ ^ 2)
        ∂(baseRho hd θ)) =
      ENNReal.ofReal (2 * (4 / (normConst θ * (1 + θ) * (2 : ℝ) ^ (1 + θ)) *
        aSeq n ^ 2 * hSeq n ^ (1 + θ))) := by
    change ENNReal.ofReal (∫ x, ((fun u ↦ ‖u - baseSuboptMap hd n u‖ ^ 2) -
      fun u ↦ ‖u - baseMapZero hd u‖ ^ 2) x ∂(baseRho hd θ)) = _
    rw [ofReal_integral_eq_lintegral_ofReal (hint1.sub hint0) (.of_forall hnn_diff),
      lintegral_congr (fun x ↦ show ENNReal.ofReal (((fun u ↦ ‖u - baseSuboptMap hd n u‖ ^ 2) -
          fun u ↦ ‖u - baseMapZero hd u‖ ^ 2) x) =
        (B₁ ∪ B₂).indicator (fun x ↦ ENNReal.ofReal (4 * aSeq n * |x (idx1 hd)|)) x from by
        dsimp only [Pi.sub_apply]
        rw [congrFun hdiff_eq x]; by_cases hx : x ∈ B₁ ∪ B₂ <;> simp [hx]),
      lintegral_indicator (hB1_m.union hB2_m),
      lintegral_union hB2_m
        ((cellSet_disjoint_sgn hd n).mono Set.inter_subset_left Set.inter_subset_left),
      hl1, hl2, ← ENNReal.ofReal_add (by positivity [normConst_pos hθ, aSeq_pos n, hSeq_pos n])
        (by positivity [normConst_pos hθ, aSeq_pos n, hSeq_pos n])]
    congr 1; ring
  have hint_eq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn_diff)
    (by positivity [normConst_pos hθ, aSeq_pos n, hSeq_pos n])).mp hofReal_int
  rw [integral_sub hint1 hint0, ← hgp1, ← hgp0] at hint_eq; linarith

end Papers.arxiv_2609_35574
