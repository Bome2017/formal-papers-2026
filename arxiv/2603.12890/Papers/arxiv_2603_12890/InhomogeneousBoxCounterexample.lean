module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alamgir Hossain, "Study of attractors and
   fractal functions on the product spaces and Dimensional aspects", arXiv:2603.12890,
   https://arxiv.org/abs/2603.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Papers.arxiv_2603_12890.ProductInhomogeneousAttractor

/-!
# Infinite-Dimensional Counterexample for Inhomogeneous Upper Box Dimension

Companion module to `Papers.arxiv_2603_12890.ProductInhomogeneousAttractor` constructing a
concrete iterated function system with condensation on the separable Hilbert sequence space
$\ell^2(\mathbb{N})$ whose inhomogeneous branches $\{C, f_0(F_C), f_1(F_C)\}$ are pairwise
disjoint and satisfy $\max\{\overline{\dim}_B F_\emptyset, \overline{\dim}_B C\} \le 1/2$, while
$1 \le \overline{\dim}_B F_C$. This demonstrates why the finite-dimensional Euclidean similarity
structure in Theorem `dotinha`, Part 2 (`arXiv:2603.12890v1`, Section 4) cannot be dropped.

## Main declarations

- `L2Nat`, `l2CounterexampleMap`, `isHyperbolicIFSWith_l2CounterexampleMap`,
  `l2CounterexampleCondensation`: contractive pair $(f_0, f_1)$ and singleton condensation set
  $C = \{e_0\}$ on $\ell^2(\mathbb{N})$.
- `pairwise_disjoint_l2Counterexample_branches`,
  `upperBoxDim_l2Counterexample_attractor_le_half`,
  `one_le_upperBoxDim_l2Counterexample_inhomAttractor`,
  `erratum_inhom_upperBoxDim_l2_counterexample`: branch disjointness, upper box dimension bounds
  for $F_\emptyset$ and $F_C$, and combined counterexample theorem.

## Source correspondence

- Section 4 (`\label{secforina}`, Theorem `\label{dotinha}`, Part 2):
  `erratum_inhom_upperBoxDim_l2_counterexample`.

## Formalization Notes

- **Theorem `dotinha`, Part 2 (Section 4, lines 501–508)**: In `arXiv:2603.12890v1`, Theorem
  `dotinha` Part 2 omits repeating the finite-dimensional Euclidean similarity hypotheses of
  Section 2.9 (`Theorem doinhomoprsets`). `erratum_inhom_upperBoxDim_l2_counterexample` shows that
  on $\ell^2(\mathbb{N})$ the bound fails even for $m = 1$ with pairwise disjoint branches.
-/

public section

namespace Papers.arxiv_2603_12890

open Set Filter TopologicalSpace Metric MeasureTheory
open scoped NNReal ENNReal Topology

section L2Counterexample

/-- The Hilbert sequence space $\ell^2(\mathbb{N})$ used to illustrate that the Euclidean
finite-dimensionality hypothesis in Theorem `dotinha`, Part 2 cannot be dropped. -/
abbrev L2Nat := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def l2SeqMap (i : Fin 2) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (if i.1 = 0 then (1 / 2 : ℝ) else 0) + (1 / 8 : ℝ) * a 1
  | 2 => (if i.1 = 1 then (1 / 2 : ℝ) else 0) + (1 / 8 : ℝ) * a 2
  | 3 => if i.1 = 0 then (1 / 2 : ℝ) * a 0 else 0
  | 4 => if i.1 = 1 then (1 / 2 : ℝ) * a 0 else 0
  | k + 5 => if k % 2 = i.1 then (1 / 2 : ℝ) * a (k / 2 + 3) else 0

private noncomputable def l2RawMap (i : Fin 2) (x : L2Nat) : ℕ → ℝ :=
  l2SeqMap i (fun m ↦ x m)

@[simp] private lemma l2RawMap_zero (i : Fin 2) (x : L2Nat) : l2RawMap i x 0 = 0 := rfl

private lemma l2RawMap_one (i : Fin 2) (x : L2Nat) :
    l2RawMap i x 1 = (if i.1 = 0 then (1 / 2 : ℝ) else 0) + (1 / 8 : ℝ) * x 1 := rfl

private lemma l2RawMap_two (i : Fin 2) (x : L2Nat) :
    l2RawMap i x 2 = (if i.1 = 1 then (1 / 2 : ℝ) else 0) + (1 / 8 : ℝ) * x 2 := rfl

private lemma l2RawMap_three (i : Fin 2) (x : L2Nat) :
    l2RawMap i x 3 = if i.1 = 0 then (1 / 2 : ℝ) * x 0 else 0 := rfl

private lemma l2RawMap_four (i : Fin 2) (x : L2Nat) :
    l2RawMap i x 4 = if i.1 = 1 then (1 / 2 : ℝ) * x 0 else 0 := rfl

private lemma l2RawMap_odd_ge_five (i : Fin 2) (x : L2Nat) (n : ℕ) :
    l2RawMap i x (2 * n + 5) = if i.1 = 0 then (1 / 2 : ℝ) * x (n + 3) else 0 := by
  have h5 : 2 * n + 5 = (2 * n) + 5 := rfl
  rw [h5, l2RawMap, l2SeqMap]; simp [eq_comm]

private lemma l2RawMap_even_ge_six (i : Fin 2) (x : L2Nat) (n : ℕ) :
    l2RawMap i x (2 * n + 6) = if i.1 = 1 then (1 / 2 : ℝ) * x (n + 3) else 0 := by
  have h6 : 2 * n + 6 = (2 * n + 1) + 5 := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [h6, l2RawMap, l2SeqMap]; simp [hmod, hdiv, eq_comm]

private lemma l2SeqMap_add_five (i : Fin 2) (a : ℕ → ℝ) (k : ℕ) :
    l2SeqMap i a (k + 5) = if k % 2 = i.1 then (1 / 2 : ℝ) * a (k / 2 + 3) else 0 := rfl

private lemma l2SeqMap_odd_ge_five (i : Fin 2) (a : ℕ → ℝ) (n : ℕ) :
    l2SeqMap i a (2 * n + 5) = if i.1 = 0 then (1 / 2 : ℝ) * a (n + 3) else 0 := by
  have h5 : 2 * n + 5 = (2 * n) + 5 := rfl
  rw [h5, l2SeqMap_add_five]; simp [eq_comm]

private lemma l2SeqMap_even_ge_six (i : Fin 2) (a : ℕ → ℝ) (n : ℕ) :
    l2SeqMap i a (2 * n + 6) = if i.1 = 1 then (1 / 2 : ℝ) * a (n + 3) else 0 := by
  have h6 : 2 * n + 6 = (2 * n + 1) + 5 := by omega
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [h6, l2SeqMap_add_five]; simp [hmod, hdiv, eq_comm]

private lemma l2Diff_head_sum (i : Fin 2) (a b : ℕ → ℝ) :
    ‖l2SeqMap i a 0 - l2SeqMap i b 0‖ ^ 2 +
      (‖l2SeqMap i a 1 - l2SeqMap i b 1‖ ^ 2 +
        (‖l2SeqMap i a 2 - l2SeqMap i b 2‖ ^ 2 +
          (‖l2SeqMap i a 3 - l2SeqMap i b 3‖ ^ 2 +
            ‖l2SeqMap i a 4 - l2SeqMap i b 4‖ ^ 2))) =
    (1 / 4 : ℝ) * ‖a 0 - b 0‖ ^ 2 +
      (1 / 64 : ℝ) * ‖a 1 - b 1‖ ^ 2 +
      (1 / 64 : ℝ) * ‖a 2 - b 2‖ ^ 2 := by
  have h1 : ‖l2SeqMap i a 1 - l2SeqMap i b 1‖ ^ 2 = (1 / 64 : ℝ) * ‖a 1 - b 1‖ ^ 2 := by
    simp only [l2SeqMap, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    ring
  have h2 : ‖l2SeqMap i a 2 - l2SeqMap i b 2‖ ^ 2 = (1 / 64 : ℝ) * ‖a 2 - b 2‖ ^ 2 := by
    simp only [l2SeqMap, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    ring
  rw [h1, h2]
  fin_cases i <;> simp [l2SeqMap, ← mul_sub, norm_mul, mul_pow, sq_abs] <;> ring

attribute [irreducible] l2SeqMap

private lemma summable_l2SeqDiff (i : Fin 2) (a b : ℕ → ℝ)
    (hab : Summable (fun n ↦ ‖a n - b n‖ ^ 2)) :
    Summable (fun m ↦ ‖l2SeqMap i a m - l2SeqMap i b m‖ ^ 2) := by
  have hbase : Summable (fun n ↦ (1 / 4 : ℝ) * ‖a (n + 3) - b (n + 3)‖ ^ 2) :=
    ((summable_nat_add_iff 3).mpr hab).mul_left _
  have hterm : ∀ n : ℕ, ‖(1 / 2 : ℝ) * a (n + 3) - (1 / 2 : ℝ) * b (n + 3)‖ ^ 2 =
      (1 / 4 : ℝ) * ‖a (n + 3) - b (n + 3)‖ ^ 2 := fun n ↦ by
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by norm_num)]
    ring
  have heven : Summable (fun n : ℕ ↦
      ‖l2SeqMap i a (2 * n + 5) - l2SeqMap i b (2 * n + 5)‖ ^ 2) := by
    fin_cases i
    · simp only [Fin.zero_eta, l2SeqMap_odd_ge_five, Fin.val_zero, ↓reduceIte, hterm]; exact hbase
    · simp [l2SeqMap_odd_ge_five, summable_zero]
  have hodd : Summable (fun n : ℕ ↦
      ‖l2SeqMap i a (2 * n + 6) - l2SeqMap i b (2 * n + 6)‖ ^ 2) := by
    fin_cases i
    · simp [l2SeqMap_even_ge_six, summable_zero]
    · simp only [Fin.mk_one, l2SeqMap_even_ge_six, Fin.val_one, ↓reduceIte, hterm]; exact hbase
  exact (summable_nat_add_iff (f := fun m ↦ ‖l2SeqMap i a m - l2SeqMap i b m‖ ^ 2) 5).mp
    (heven.even_add_odd hodd)

private lemma tsum_split_five (f : ℕ → ℝ) (hf : Summable f) :
    ∑' m, f m = (f 0 + (f 1 + (f 2 + (f 3 + f 4)))) + ∑' b, f (b + 5) := by
  rw [hf.tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mpr hf).tsum_eq_zero_add,
    ((summable_nat_add_iff 2).mpr hf).tsum_eq_zero_add,
    ((summable_nat_add_iff 3).mpr hf).tsum_eq_zero_add,
    ((summable_nat_add_iff 4).mpr hf).tsum_eq_zero_add]
  simp only [zero_add, add_assoc]

private lemma tsum_even_add_odd_real {g : ℕ → ℝ}
    (heven : Summable (fun n ↦ g (2 * n))) (hodd : Summable (fun n ↦ g (2 * n + 1))) :
    ∑' k, g k = ∑' n, g (2 * n) + ∑' n, g (2 * n + 1) :=
  (heven.hasSum.even_add_odd hodd.hasSum).tsum_eq

private lemma tsum_l2SeqDiff (i : Fin 2) (a b : ℕ → ℝ)
    (hab : Summable (fun n ↦ ‖a n - b n‖ ^ 2)) :
    ∑' m, ‖l2SeqMap i a m - l2SeqMap i b m‖ ^ 2 =
      (1 / 4 : ℝ) * ‖a 0 - b 0‖ ^ 2 +
        (1 / 64 : ℝ) * ‖a 1 - b 1‖ ^ 2 +
        (1 / 64 : ℝ) * ‖a 2 - b 2‖ ^ 2 +
        (1 / 4 : ℝ) * ∑' n, ‖a (n + 3) - b (n + 3)‖ ^ 2 := by
  have hsplit5 := summable_l2SeqDiff i a b hab
  have htail : Summable (fun k : ℕ ↦ ‖l2SeqMap i a (k + 5) - l2SeqMap i b (k + 5)‖ ^ 2) :=
    (summable_nat_add_iff 5).mpr hsplit5
  have heven : Summable (fun n : ℕ ↦
      ‖l2SeqMap i a (2 * n + 5) - l2SeqMap i b (2 * n + 5)‖ ^ 2) :=
    htail.comp_injective fun u v huv ↦ by omega
  have hodd : Summable (fun n : ℕ ↦
      ‖l2SeqMap i a (2 * n + 6) - l2SeqMap i b (2 * n + 6)‖ ^ 2) :=
    htail.comp_injective fun u v huv ↦ by omega
  have hterm : ∀ n : ℕ, ‖(1 / 2 : ℝ) * a (n + 3) - (1 / 2 : ℝ) * b (n + 3)‖ ^ 2 =
      (1 / 4 : ℝ) * ‖a (n + 3) - b (n + 3)‖ ^ 2 := fun n ↦ by
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by norm_num)]
    ring
  rw [tsum_split_five _ hsplit5, l2Diff_head_sum,
    tsum_even_add_odd_real (g := fun k ↦ ‖l2SeqMap i a (k + 5) - l2SeqMap i b (k + 5)‖ ^ 2)
      heven hodd]
  fin_cases i
  · simp only [Fin.zero_eta, l2SeqMap_odd_ge_five, l2SeqMap_even_ge_six, Fin.val_zero, ↓reduceIte,
      Nat.zero_ne_one, sub_self, norm_zero, sq, mul_zero, tsum_zero, add_zero]
    simp_rw [← sq, hterm]
    rw [tsum_mul_left]
  · simp only [Fin.mk_one, l2SeqMap_odd_ge_five, l2SeqMap_even_ge_six, Fin.val_one, ↓reduceIte,
      Nat.one_ne_zero, sub_self, norm_zero, sq, mul_zero, tsum_zero, zero_add]
    simp_rw [← sq, hterm]
    rw [tsum_mul_left]

private lemma summable_l2Diff (i : Fin 2) (x y : L2Nat) :
    Summable (fun m ↦ ‖l2RawMap i x m - l2RawMap i y m‖ ^ 2) := by
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hx : Summable (fun n ↦ ‖x n - y n‖ ^ 2) := by
    have h := (memℓp_gen_iff (p := 2) hp2).mp (lp.memℓp (x - y))
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] using h
  exact summable_l2SeqDiff i (fun m ↦ x m) (fun m ↦ y m) hx

private lemma tsum_l2Diff (i : Fin 2) (x y : L2Nat) :
    ∑' m, ‖l2RawMap i x m - l2RawMap i y m‖ ^ 2 =
      (1 / 4 : ℝ) * ‖x 0 - y 0‖ ^ 2 +
        (1 / 64 : ℝ) * ‖x 1 - y 1‖ ^ 2 +
        (1 / 64 : ℝ) * ‖x 2 - y 2‖ ^ 2 +
        (1 / 4 : ℝ) * ∑' n, ‖x (n + 3) - y (n + 3)‖ ^ 2 := by
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hx : Summable (fun n ↦ ‖x n - y n‖ ^ 2) := by
    have h := (memℓp_gen_iff (p := 2) hp2).mp (lp.memℓp (x - y))
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] using h
  exact tsum_l2SeqDiff i (fun m ↦ x m) (fun m ↦ y m) hx

private lemma l2RawMap_mem_lp (i : Fin 2) (x : L2Nat) : Memℓp (l2RawMap i x) 2 := by
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h0 : Memℓp (l2RawMap i 0) 2 := by
    rw [memℓp_gen_iff (p := 2) hp2]
    refine summable_of_ne_finset_zero (s := {1, 2}) fun m hm ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases m with _ | _ | _ | _ | _ | k
    · simp [l2RawMap_zero]
    · exact absurd rfl hm.1
    · exact absurd rfl hm.2
    · simp [l2RawMap_three]
    · simp [l2RawMap_four]
    · simp [l2RawMap, l2SeqMap_add_five]
  have hdiff : Memℓp (l2RawMap i x - l2RawMap i 0) 2 := by
    rw [memℓp_gen_iff (p := 2) hp2]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact summable_l2Diff i x 0
  simpa using hdiff.add h0

/-- The two contractive maps $f_0, f_1 : \ell^2(\mathbb{N}) \to \ell^2(\mathbb{N})$ used in the
non-Euclidean counterexample to Theorem `dotinha`, Part 2. -/
noncomputable def l2CounterexampleMap (i : Fin 2) (x : L2Nat) : L2Nat :=
  ⟨l2RawMap i x, l2RawMap_mem_lp i x⟩

private lemma l2CounterexampleMap_apply (i : Fin 2) (x : L2Nat) (m : ℕ) :
    l2CounterexampleMap i x m = l2RawMap i x m := rfl

theorem l2CounterexampleMap_zero_coord (i : Fin 2) (x : L2Nat) :
    l2CounterexampleMap i x 0 = 0 := by
  rw [l2CounterexampleMap_apply, l2RawMap_zero]

private lemma lp_sub_coord (x y : L2Nat) (m : ℕ) : (x - y) m = x m - y m := by
  rw [lp.coeFn_sub, Pi.sub_apply]

private lemma l2CounterexampleMap_sub_coord (i : Fin 2) (x y : L2Nat) (m : ℕ) :
    (l2CounterexampleMap i x - l2CounterexampleMap i y) m = l2RawMap i x m - l2RawMap i y m := by
  rw [lp.coeFn_sub, Pi.sub_apply, l2CounterexampleMap_apply, l2CounterexampleMap_apply]

theorem dist_l2CounterexampleMap_le (i : Fin 2) (x y : L2Nat) :
    dist (l2CounterexampleMap i x) (l2CounterexampleMap i y) ≤ (1 / 2 : ℝ) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp2 (l2CounterexampleMap i x - l2CounterexampleMap i y)
  have h2 := lp.norm_rpow_eq_tsum hp2 (x - y)
  have hx : Summable (fun n ↦ ‖(x - y) n‖ ^ 2) := by
    have h := (memℓp_gen_iff (p := 2) hp2).mp (lp.memℓp (x - y))
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  simp_rw [l2CounterexampleMap_sub_coord] at h1
  simp_rw [lp_sub_coord] at h2 hx
  rw [hx.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hx).tsum_eq_zero_add,
    ((summable_nat_add_iff 2).mpr hx).tsum_eq_zero_add] at h2
  have hle : ‖l2CounterexampleMap i x - l2CounterexampleMap i y‖ ^ 2 ≤
      (1 / 4 : ℝ) * ‖x - y‖ ^ 2 := by
    rw [h1, tsum_l2Diff i x y, h2]
    have hnn0 : 0 ≤ ‖x 0 - y 0‖ ^ 2 := sq_nonneg _
    have hnn1 : 0 ≤ ‖x 1 - y 1‖ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ‖x 2 - y 2‖ ^ 2 := sq_nonneg _
    have hnnt : 0 ≤ ∑' n, ‖x (n + 1 + 1 + 1) - y (n + 1 + 1 + 1)‖ ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hsq : ‖l2CounterexampleMap i x - l2CounterexampleMap i y‖ ^ 2 ≤
      ((1 / 2 : ℝ) * ‖x - y‖) ^ 2 := by
    linarith [show ((1 / 2 : ℝ) * ‖x - y‖) ^ 2 = (1 / 4 : ℝ) * ‖x - y‖ ^ 2 by ring]
  by_contra hlt
  push Not at hlt
  have hsq_lt := sq_lt_sq'
    (by linarith [norm_nonneg (l2CounterexampleMap i x - l2CounterexampleMap i y),
      norm_nonneg (x - y)])
    hlt
  exact not_lt_of_ge hsq hsq_lt

/-- The pair $(f_0, f_1)$ is a hyperbolic IFS on $\ell^2(\mathbb{N})$ with contraction factor
$1/2$. -/
theorem isHyperbolicIFSWith_l2CounterexampleMap :
    Dynamics.IsHyperbolicIFSWith (1 / 2 : ℝ≥0) l2CounterexampleMap := by
  refine Dynamics.isHyperbolicIFSWith_of_dist_le (by norm_num) (by norm_num) fun i x y ↦ ?_
  simpa using dist_l2CounterexampleMap_le i x y

/-- The singleton condensation set $C = \{e_0\} \subset \ell^2(\mathbb{N})$. -/
@[expose] noncomputable def l2CounterexampleCondensation : NonemptyCompacts L2Nat :=
  ⟨⟨{lp.single 2 0 1}, isCompact_singleton⟩, singleton_nonempty _⟩

@[simp] theorem coe_l2CounterexampleCondensation :
    (l2CounterexampleCondensation : Set L2Nat) = {lp.single 2 0 1} := rfl

theorem upperBoxDim_l2Counterexample_condensation_eq_zero :
    Metric.upperBoxDim (l2CounterexampleCondensation : Set L2Nat) = 0 := by
  rw [coe_l2CounterexampleCondensation, Metric.upperBoxDim_singleton]

private lemma l2Counterexample_closedBall_mapsTo (i : Fin 2) :
    MapsTo (l2CounterexampleMap i) (Metric.closedBall (0 : L2Nat) 1)
      (Metric.closedBall (0 : L2Nat) 1) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hcoord : ∀ m : ℕ, ‖x m‖ ≤ 1 := fun m ↦
    (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x m).trans hx
  have h1 := lp.norm_rpow_eq_tsum hp2 (l2CounterexampleMap i x)
  have h2 := lp.norm_rpow_eq_tsum hp2 x
  have hxsum : Summable (fun n ↦ ‖x n‖ ^ (2 : ℝ)) := by
    simpa using (memℓp_gen_iff (p := 2) hp2).mp (lp.memℓp x)
  have hysum : Summable (fun m ↦ ‖l2RawMap i x m‖ ^ (2 : ℝ)) := by
    simpa using (memℓp_gen_iff (p := 2) hp2).mp (l2RawMap_mem_lp i x)
  simp_rw [l2CounterexampleMap_apply] at h1 h2 hxsum
  have htail_eq :
      ∑' k : ℕ, ‖l2RawMap i x (k + 5)‖ ^ (2 : ℝ) =
        ∑' k : ℕ, ‖l2RawMap i x (k + 5) - l2RawMap i 0 (k + 5)‖ ^ (2 : ℝ) := by
    refine tsum_congr fun k ↦ ?_
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · have h2n : 2 * n + 5 = n + n + 5 := by omega
      rw [← h2n, l2RawMap_odd_ge_five, l2RawMap_odd_ge_five]; simp
    · have h2n : 2 * n + 1 + 5 = 2 * n + 6 := by omega
      rw [h2n, l2RawMap_even_ge_six, l2RawMap_even_ge_six]; simp
  have htail_le :
      ∑' k : ℕ, ‖l2RawMap i x (k + 5)‖ ^ (2 : ℝ) ≤
        (1 / 4 : ℝ) * ∑' n, ‖x (n + 3)‖ ^ (2 : ℝ) := by
    simp only [Real.rpow_two] at htail_eq ⊢
    have hdiff := tsum_l2Diff i x 0
    have hsplit5 := summable_l2Diff i x 0
    rw [hsplit5.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hsplit5).tsum_eq_zero_add,
      ((summable_nat_add_iff 2).mpr hsplit5).tsum_eq_zero_add,
      ((summable_nat_add_iff 3).mpr hsplit5).tsum_eq_zero_add,
      ((summable_nat_add_iff 4).mpr hsplit5).tsum_eq_zero_add] at hdiff
    simp only [zero_add, add_assoc, l2RawMap_zero, l2RawMap_one, l2RawMap_two, l2RawMap_three,
      l2RawMap_four, lp.coeFn_zero, Pi.zero_apply, sub_zero] at hdiff
    rw [htail_eq]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero,
        zero_ne_one, mul_zero, sub_self, sub_zero, norm_zero, norm_mul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8),
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_pow, add_sub_add_left_eq_sub, zero_add] at hdiff <;>
      norm_num at hdiff <;>
      { simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs, sq_abs] at htail_eq ⊢
        linarith }
  have h012_le :
      ‖l2RawMap i x 0‖ ^ (2 : ℝ) +
        (‖l2RawMap i x 1‖ ^ (2 : ℝ) +
          (‖l2RawMap i x 2‖ ^ (2 : ℝ) +
            (‖l2RawMap i x 3‖ ^ (2 : ℝ) + ‖l2RawMap i x 4‖ ^ (2 : ℝ)))) ≤ 46 / 64 := by
    have hb0 : x 0 ^ 2 ≤ 1 := by
      have : ‖x 0‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x 0)]) (hcoord 0)
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hb1 : x 1 ^ 2 ≤ 1 := by
      have : ‖x 1‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x 1)]) (hcoord 1)
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hb2 : x 2 ^ 2 ≤ 1 := by
      have : ‖x 2‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x 2)]) (hcoord 2)
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hb1_shift : ‖(1 / 2 : ℝ) + (1 / 8 : ℝ) * x 1‖ ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
      have habs : ‖(1 / 2 : ℝ) + (1 / 8 : ℝ) * x 1‖ ≤ 5 / 8 := by
        calc ‖(1 / 2 : ℝ) + (1 / 8 : ℝ) * x 1‖
            ≤ ‖(1 / 2 : ℝ)‖ + ‖(1 / 8 : ℝ) * x 1‖ := norm_add_le _ _
          _ ≤ 1 / 2 + (1 / 8) * 1 := by
              rw [Real.norm_of_nonneg (by norm_num), norm_mul, Real.norm_of_nonneg (by norm_num)]
              linarith [hcoord 1]
          _ = 5 / 8 := by norm_num
      exact sq_le_sq' (by linarith [norm_nonneg ((1 / 2 : ℝ) + (1 / 8 : ℝ) * x 1)]) habs
    have hb2_shift : ‖(1 / 2 : ℝ) + (1 / 8 : ℝ) * x 2‖ ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
      have habs : ‖(1 / 2 : ℝ) + (1 / 8 : ℝ) * x 2‖ ≤ 5 / 8 := by
        calc ‖(1 / 2 : ℝ) + (1 / 8 : ℝ) * x 2‖
            ≤ ‖(1 / 2 : ℝ)‖ + ‖(1 / 8 : ℝ) * x 2‖ := norm_add_le _ _
          _ ≤ 1 / 2 + (1 / 8) * 1 := by
              rw [Real.norm_of_nonneg (by norm_num), norm_mul, Real.norm_of_nonneg (by norm_num)]
              linarith [hcoord 2]
          _ = 5 / 8 := by norm_num
      exact sq_le_sq' (by linarith [norm_nonneg ((1 / 2 : ℝ) + (1 / 8 : ℝ) * x 2)]) habs
    have hsq1 : ((1 / 8 : ℝ) * x 1) ^ 2 = (1 / 64 : ℝ) * x 1 ^ 2 := by ring
    have hsq2 : ((1 / 8 : ℝ) * x 2) ^ 2 = (1 / 64 : ℝ) * x 2 ^ 2 := by ring
    simp only [Real.norm_eq_abs, sq_abs] at hb1_shift hb2_shift
    simp only [Real.rpow_two]
    fin_cases i <;>
      simp only [l2RawMap_zero, l2RawMap_one, l2RawMap_two, l2RawMap_three, l2RawMap_four,
        Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, zero_ne_one,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_mul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.norm_eq_abs, mul_pow, sq_abs] <;>
      norm_num <;>
      { try rw [hsq1]
        try rw [hsq2]
        linarith }
  have hle_one : ‖l2CounterexampleMap i x‖ ^ 2 ≤ 1 := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2 hysum hxsum h012_le htail_le
    rw [h1, hysum.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hysum).tsum_eq_zero_add,
      ((summable_nat_add_iff 2).mpr hysum).tsum_eq_zero_add,
      ((summable_nat_add_iff 3).mpr hysum).tsum_eq_zero_add,
      ((summable_nat_add_iff 4).mpr hysum).tsum_eq_zero_add]
    rw [hxsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hxsum).tsum_eq_zero_add,
      ((summable_nat_add_iff 2).mpr hxsum).tsum_eq_zero_add] at h2
    simp only [zero_add, Nat.add_assoc] at h2 ⊢
    have htsum_shift : ∑' b : ℕ, ‖l2RawMap i x (b + 2 + 3)‖ ^ 2 =
        ∑' b : ℕ, ‖l2RawMap i x (b + 5)‖ ^ 2 := by
      congr 1
    have hb2 : ∀ b : ℕ, b + (1 + 2) = b + 3 := fun _ ↦ by omega
    rw [htsum_shift]
    simp_rw [hb2] at h2
    have hx_sq : ‖x‖ ^ 2 ≤ 1 := by
      have : ‖x‖ ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx
      linarith
    have hx0_nn : 0 ≤ ‖x 0‖ ^ 2 := sq_nonneg _
    have hx1_nn : 0 ≤ ‖x 1‖ ^ 2 := sq_nonneg _
    have hx2_nn : 0 ≤ ‖x 2‖ ^ 2 := sq_nonneg _
    have hnnt : 0 ≤ ∑' n, ‖x (n + 3)‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    linarith
  nlinarith [norm_nonneg (l2CounterexampleMap i x)]

private lemma l2Counterexample_inhomAttractor_subset_closedBall :
    (coordInhomAttractor isHyperbolicIFSWith_l2CounterexampleMap
      l2CounterexampleCondensation : Set L2Nat) ⊆ Metric.closedBall (0 : L2Nat) 1 := by
  have hword : ∀ (l : List (Fin 2)) (y : L2Nat),
      y ∈ Metric.closedBall (0 : L2Nat) 1 →
      (l.foldr (fun i acc ↦ l2CounterexampleMap i acc) y) ∈ Metric.closedBall (0 : L2Nat) 1 := by
    intro l; induction l with
    | nil => intro y hy; exact hy
    | cons i l ih => intro y hy; exact l2Counterexample_closedBall_mapsTo i (ih y hy)
  have hC : (l2CounterexampleCondensation : Set L2Nat) ⊆ Metric.closedBall (0 : L2Nat) 1 := by
    intro x hx; rw [coe_l2CounterexampleCondensation, mem_singleton_iff] at hx
    rw [hx, Metric.mem_closedBall, dist_zero_right, lp.norm_single (by norm_num)]; norm_num
  rw [coe_coordInhomAttractor_eq_orbital_union_attractor]
  rintro x (hxO | hxA)
  · rcases (mem_coordOrbitalSet_iff _ _ _).mp hxO with ⟨n, hxn⟩
    have hex : ∀ (m : ℕ) {z : L2Nat},
        z ∈ (Dynamics.setHutchinsonOp l2CounterexampleMap)^[m]
          (l2CounterexampleCondensation : Set L2Nat) →
        ∃ l : List (Fin 2), ∃ y ∈ (l2CounterexampleCondensation : Set L2Nat),
          l.foldr (fun i acc ↦ l2CounterexampleMap i acc) y = z := by
      intro m; induction m with
      | zero => intro z hz; exact ⟨[], z, hz, rfl⟩
      | succ m ih =>
        intro z hz; rw [Function.iterate_succ_apply'] at hz
        rcases Dynamics.mem_setHutchinsonOp_iff.mp hz with ⟨i, u, hu, rfl⟩
        rcases ih hu with ⟨l, y, hy, rfl⟩; exact ⟨i :: l, y, hy, rfl⟩
    rcases hex n hxn with ⟨l, y, hy, rfl⟩
    exact hword l y (hC hy)
  · have hsubA : (isHyperbolicIFSWith_l2CounterexampleMap.attractor : Set L2Nat) ⊆
        Metric.closedBall (0 : L2Nat) 1 := by
      rw [Dynamics.IsHyperbolicIFSWith.attractor_eq isHyperbolicIFSWith_l2CounterexampleMap]
      exact Dynamics.attractor_subset_of_mapsTo
        isHyperbolicIFSWith_l2CounterexampleMap.isHyperbolicIFS
        Metric.isClosed_closedBall (Metric.nonempty_closedBall.mpr zero_le_one)
        l2Counterexample_closedBall_mapsTo
    exact hsubA hxA

/-- The three inhomogeneous branches $\{C, f_0(F_C), f_1(F_C)\}$ are pairwise disjoint in
$\ell^2(\mathbb{N})$. -/
theorem pairwise_disjoint_l2Counterexample_branches :
    Pairwise fun i j : Fin 3 ↦
      Disjoint
        (coordInhomBranchSet l2CounterexampleMap l2CounterexampleCondensation i
          (coordInhomAttractor isHyperbolicIFSWith_l2CounterexampleMap
            l2CounterexampleCondensation : Set L2Nat))
        (coordInhomBranchSet l2CounterexampleMap l2CounterexampleCondensation j
          (coordInhomAttractor isHyperbolicIFSWith_l2CounterexampleMap
            l2CounterexampleCondensation : Set L2Nat)) := by
  have h1_bounds : ∀ y ∈ (coordInhomAttractor isHyperbolicIFSWith_l2CounterexampleMap
      l2CounterexampleCondensation : Set L2Nat), 3 / 8 ≤ l2CounterexampleMap 0 y 1 ∧
      l2CounterexampleMap 1 y 1 ≤ 1 / 8 := by
    intro y hy
    have hyn : ‖y‖ ≤ 1 := by
      have := l2Counterexample_inhomAttractor_subset_closedBall hy
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hy1 : |y 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) y 1).trans hyn
    rcases abs_le.mp hy1 with ⟨hlo, hhi⟩
    have h0 : l2CounterexampleMap 0 y 1 = 1 / 2 + (1 / 8) * y 1 := by
      rw [l2CounterexampleMap_apply, l2RawMap_one]; simp
    have h1 : l2CounterexampleMap 1 y 1 = (1 / 8) * y 1 := by
      rw [l2CounterexampleMap_apply, l2RawMap_one]; simp
    rw [h0, h1]
    constructor <;> linarith
  intro i j hij
  rw [disjoint_left]; intro z hzi hzj
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · simp only [Fin.zero_eta, coordInhomBranchSet_zero,
      coe_l2CounterexampleCondensation, mem_singleton_iff] at hzi hzj
    rcases hzj with ⟨y, _, rfl⟩
    have h0 := congrArg (fun u : L2Nat ↦ u 0) hzi
    rw [l2CounterexampleMap_zero_coord, lp.single_apply] at h0; simp at h0
  · simp only [Fin.zero_eta, coordInhomBranchSet_zero,
      coe_l2CounterexampleCondensation, mem_singleton_iff] at hzi hzj
    rcases hzj with ⟨y, _, rfl⟩
    have h0 := congrArg (fun u : L2Nat ↦ u 0) hzi
    rw [l2CounterexampleMap_zero_coord, lp.single_apply] at h0; simp at h0
  · simp only [Fin.zero_eta, coordInhomBranchSet_zero,
      coe_l2CounterexampleCondensation, mem_singleton_iff] at hzi hzj
    rcases hzi with ⟨y, _, rfl⟩
    have h0 := congrArg (fun u : L2Nat ↦ u 0) hzj
    rw [l2CounterexampleMap_zero_coord, lp.single_apply] at h0; simp at h0
  · exact hij rfl
  · simp only [Fin.mk_one] at hzi hzj
    rcases hzi with ⟨x, hx, rfl⟩; rcases hzj with ⟨y, hy, heq⟩
    have h1 := congrArg (fun u : L2Nat ↦ u 1) heq
    simp only [Fin.mk_one, Fin.zero_eta] at h1
    linarith [(h1_bounds x hx).1, (h1_bounds y hy).2]
  · simp only [Fin.zero_eta, coordInhomBranchSet_zero,
      coe_l2CounterexampleCondensation, mem_singleton_iff] at hzi hzj
    rcases hzi with ⟨y, _, rfl⟩
    have h0 := congrArg (fun u : L2Nat ↦ u 0) hzj
    rw [l2CounterexampleMap_zero_coord, lp.single_apply] at h0; simp at h0
  · simp only [Fin.mk_one] at hzi hzj
    rcases hzi with ⟨x, hx, rfl⟩; rcases hzj with ⟨y, hy, heq⟩
    have h1 := congrArg (fun u : L2Nat ↦ u 1) heq
    simp only [Fin.mk_one, Fin.zero_eta] at h1
    linarith [(h1_bounds y hy).1, (h1_bounds x hx).2]
  · exact hij rfl

/-- The homogeneous attractor $F_\emptyset$ has upper box dimension at most $1/2$. -/
theorem upperBoxDim_l2Counterexample_attractor_le_half :
    Metric.upperBoxDim (isHyperbolicIFSWith_l2CounterexampleMap.attractor : Set L2Nat) ≤
      (1 / 2 : ℝ≥0) := by
  let F₀ : Set L2Nat := isHyperbolicIFSWith_l2CounterexampleMap.attractor
  let H₀ : Set L2Nat := {x : L2Nat | x 0 = 0 ∧ ∀ m : ℕ, 3 ≤ m → x m = 0}
  have hH₀_closed : IsClosed H₀ := by
    have h0 : IsClosed {x : L2Nat | x 0 = 0} :=
      isClosed_singleton.preimage (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).continuous
    have hm : IsClosed (⋂ m : ℕ, ⋂ (_ : 3 ≤ m), {x : L2Nat | x m = 0}) :=
      isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
        isClosed_singleton.preimage (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 m).continuous
    convert h0.inter hm using 1
    ext x; simp [H₀]
  have hF₀_sub : F₀ ⊆ H₀ := by
    dsimp [F₀]
    rw [Dynamics.IsHyperbolicIFSWith.attractor_eq isHyperbolicIFSWith_l2CounterexampleMap]
    refine Dynamics.attractor_subset_of_mapsTo
      isHyperbolicIFSWith_l2CounterexampleMap.isHyperbolicIFS
      hH₀_closed ⟨0, by simp [H₀]⟩ fun i x hx ↦ ?_
    refine ⟨l2CounterexampleMap_zero_coord i x, fun m hm3 ↦ ?_⟩
    rw [l2CounterexampleMap_apply]
    rcases m with _ | _ | _ | _ | _ | t
    · omega
    · omega
    · omega
    · rw [l2RawMap_three, hx.1]; simp
    · rw [l2RawMap_four, hx.1]; simp
    · simp only [l2RawMap, l2SeqMap_add_five]
      split_ifs
      · rw [hx.2 (t / 2 + 3) (by omega), mul_zero]
      · rfl
  have hlip_H₀ : ∀ i : Fin 2, LipschitzOnWith (1 / 4 : ℝ≥0) (l2CounterexampleMap i) H₀ := by
    intro i x hx y hy
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have h1 := lp.norm_rpow_eq_tsum hp2 (l2CounterexampleMap i x - l2CounterexampleMap i y)
    have h2 := lp.norm_rpow_eq_tsum hp2 (x - y)
    have hxs : Summable (fun n ↦ ‖(x - y) n‖ ^ 2) := by
      have h := (memℓp_gen_iff (p := 2) hp2).mp (lp.memℓp (x - y))
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    simp_rw [l2CounterexampleMap_sub_coord] at h1
    simp_rw [lp_sub_coord] at h2 hxs
    rw [hxs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hxs).tsum_eq_zero_add,
      ((summable_nat_add_iff 2).mpr hxs).tsum_eq_zero_add] at h2
    have h0eq : x 0 - y 0 = 0 := by rw [hx.1, hy.1, sub_self]
    have htail0 : ∑' n, ‖x (n + 3) - y (n + 3)‖ ^ 2 = 0 := by
      have hzero : ∀ n : ℕ, ‖x (n + 3) - y (n + 3)‖ ^ 2 = 0 := fun n ↦ by
        rw [hx.2 (n + 3) (by omega), hy.2 (n + 3) (by omega), sub_self, norm_zero, sq, mul_zero]
      simp_rw [hzero]; simp
    have hle : ‖l2CounterexampleMap i x - l2CounterexampleMap i y‖ ^ 2 ≤
        (1 / 16 : ℝ) * ‖x - y‖ ^ 2 := by
      simp only [zero_add, Nat.add_assoc] at h2
      have hb2 : ∀ b : ℕ, b + (1 + 2) = b + 3 := fun _ ↦ by omega
      simp_rw [hb2] at h2
      rw [h1, tsum_l2Diff i x y, h2, h0eq, htail0]
      simp only [zero_add, norm_zero, sq, mul_zero]
      have hnn1 : 0 ≤ ‖x 1 - y 1‖ ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ ‖x 2 - y 2‖ ^ 2 := sq_nonneg _
      linarith
    have hsq : ‖l2CounterexampleMap i x - l2CounterexampleMap i y‖ ^ 2 ≤
        ((1 / 4 : ℝ) * ‖x - y‖) ^ 2 := by
      linarith [show ((1 / 4 : ℝ) * ‖x - y‖) ^ 2 = (1 / 16 : ℝ) * ‖x - y‖ ^ 2 by ring]
    have hres : ‖l2CounterexampleMap i x - l2CounterexampleMap i y‖ ≤ (1 / 4 : ℝ) * ‖x - y‖ := by
      by_contra hlt
      push Not at hlt
      have hsq_lt := sq_lt_sq'
        (by linarith [norm_nonneg (l2CounterexampleMap i x - l2CounterexampleMap i y),
          norm_nonneg (x - y)])
        hlt
      exact not_lt_of_ge hsq hsq_lt
    simpa [NNReal.coe_div, NNReal.coe_ofNat] using hres
  have hF₀_bdd : Bornology.IsBounded F₀ :=
    isHyperbolicIFSWith_l2CounterexampleMap.attractor.isCompact.isBounded
  let D : ℝ := max 1 (Metric.diam F₀)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := by linarith
  have hstep_cover : ∀ n : ℕ,
      (Metric.coveringNumber (Real.toNNReal ((1 / 4 : ℝ) ^ n * D)) F₀ : ℝ≥0∞) ≤ (2 : ℕ) ^ n := by
    intro n; induction n with
    | zero =>
      have he : Metric.ediam F₀ ≤ (Real.toNNReal ((1 / 4 : ℝ) ^ 0 * D) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
        refine Metric.ediam_le fun a ha b hb ↦ ?_
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal
          ((Metric.dist_le_diam_of_mem hF₀_bdd ha hb).trans (by simp [D]))
      simpa using ENat.toENNReal_mono (Metric.coveringNumber_le_one_of_ediam_le he)
    | succ n ih =>
      have hfix : F₀ = l2CounterexampleMap 0 '' F₀ ∪ l2CounterexampleMap 1 '' F₀ := by
        have hfp : Dynamics.hutchinsonOp l2CounterexampleMap
            isHyperbolicIFSWith_l2CounterexampleMap.continuous
            isHyperbolicIFSWith_l2CounterexampleMap.attractor =
            isHyperbolicIFSWith_l2CounterexampleMap.attractor :=
          ContractingWith.fixedPoint_isFixedPt
            (Dynamics.contractingWith_hutchinsonOp isHyperbolicIFSWith_l2CounterexampleMap)
        have h := congrArg (fun K : NonemptyCompacts L2Nat ↦ (K : Set L2Nat)) hfp
        rw [Dynamics.coe_hutchinsonOp] at h
        change (isHyperbolicIFSWith_l2CounterexampleMap.attractor : Set L2Nat) = _
        rw [← h]; ext x; simp only [mem_iUnion, mem_union, Fin.exists_fin_two]; rfl
      have hr_eq : (1 / 4 : ℝ≥0) * Real.toNNReal ((1 / 4 : ℝ) ^ n * D) =
          Real.toNNReal ((1 / 4 : ℝ) ^ (n + 1) * D) := by
        ext
        simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), pow_succ']
        ring
      have himg : ∀ i : Fin 2,
          (Metric.coveringNumber (Real.toNNReal ((1 / 4 : ℝ) ^ (n + 1) * D))
            (l2CounterexampleMap i '' F₀) : ℝ≥0∞) ≤ (2 : ℕ) ^ n := fun i ↦ by
        rw [← hr_eq]
        exact (ENat.toENNReal_mono (Metric.coveringNumber_image_le_of_lipschitzOnWith
          ((hlip_H₀ i).mono hF₀_sub))).trans ih
      let r₁ : ℝ≥0 := Real.toNNReal ((1 / 4 : ℝ) ^ (n + 1) * D)
      have hunion_enat : Metric.coveringNumber r₁ F₀ ≤
          Metric.coveringNumber r₁ (l2CounterexampleMap 0 '' F₀) +
            Metric.coveringNumber r₁ (l2CounterexampleMap 1 '' F₀) := by
        by_cases h0 : Metric.coveringNumber r₁ (l2CounterexampleMap 0 '' F₀) = ⊤
        · simp [h0]
        by_cases h1 : Metric.coveringNumber r₁ (l2CounterexampleMap 1 '' F₀) = ⊤
        · simp [h1]
        let D₁ := Metric.minimalCover r₁ (l2CounterexampleMap 0 '' F₀)
        let D₂ := Metric.minimalCover r₁ (l2CounterexampleMap 1 '' F₀)
        have hcov_u : Metric.IsCover r₁ F₀ (D₁ ∪ D₂) := by
          rw [hfix, Metric.isCover_iff_subset_iUnion_closedBall]
          have hc1 := Metric.isCover_iff_subset_iUnion_closedBall.mp
            (Metric.isCover_minimalCover h0)
          have hc2 := Metric.isCover_iff_subset_iUnion_closedBall.mp
            (Metric.isCover_minimalCover h1)
          rintro x (hx0 | hx1)
          · rcases mem_iUnion₂.mp (hc1 hx0) with ⟨y, hy, hxy⟩
            exact mem_iUnion₂.mpr ⟨y, Or.inl hy, hxy⟩
          · rcases mem_iUnion₂.mp (hc2 hx1) with ⟨y, hy, hxy⟩
            exact mem_iUnion₂.mpr ⟨y, Or.inr hy, hxy⟩
        have hsub_u : D₁ ∪ D₂ ⊆ F₀ := by
          rw [hfix]
          exact union_subset_union Metric.minimalCover_subset Metric.minimalCover_subset
        calc Metric.coveringNumber r₁ F₀
            ≤ (D₁ ∪ D₂).encard := hcov_u.coveringNumber_le_encard hsub_u
          _ ≤ D₁.encard + D₂.encard := encard_union_le D₁ D₂
          _ = _ := by rw [Metric.encard_minimalCover h0, Metric.encard_minimalCover h1]
      have hu := ENat.toENNReal_mono hunion_enat
      rw [ENat.toENNReal_add] at hu
      calc (Metric.coveringNumber _ _ : ℝ≥0∞)
          ≤ _ := hu
        _ ≤ (2 : ℕ) ^ n + (2 : ℕ) ^ n := add_le_add (himg 0) (himg 1)
        _ = (2 : ℕ) ^ (n + 1) := by push_cast; ring
  let K : ℝ≥0 := Real.toNNReal ((4 * D) ^ (1 / 2 : ℝ))
  change Metric.upperBoxDim F₀ ≤ (1 / 2 : ℝ≥0)
  refine Metric.upperBoxDim_le_of_hasBoxScaling (C := K) (s := 1 / 2)
    (Metric.hasBoxScaling_iff.mpr ⟨hF₀_bdd, fun ε hε0 hε1 ↦ ?_⟩)
  let n : ℕ := Nat.ceil (Real.log (D / (ε : ℝ)) / Real.log 4)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hdiv1 : 1 ≤ D / (ε : ℝ) :=
    (one_le_div (NNReal.coe_pos.mpr hε0)).mpr ((NNReal.coe_le_coe.mpr hε1).trans hD1)
  have hlog_nn : 0 ≤ Real.log (D / (ε : ℝ)) / Real.log 4 :=
    div_nonneg (Real.log_nonneg hdiv1) hlog4.le
  have hn_ge : Real.log (D / (ε : ℝ)) / Real.log 4 ≤ (n : ℝ) := Nat.le_ceil _
  have hn_lt : (n : ℝ) < Real.log (D / (ε : ℝ)) / Real.log 4 + 1 :=
    Nat.ceil_lt_add_one hlog_nn
  have h4n_ge : D / (ε : ℝ) ≤ (4 : ℝ) ^ n := by
    have h1 : Real.log (D / (ε : ℝ)) ≤ (n : ℝ) * Real.log 4 := (div_le_iff₀ hlog4).mp hn_ge
    calc D / (ε : ℝ) = Real.exp (Real.log (D / (ε : ℝ))) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((n : ℝ) * Real.log 4) := Real.exp_le_exp.mpr h1
      _ = (4 : ℝ) ^ n := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h4n_le : (4 : ℝ) ^ n ≤ 4 * (D / (ε : ℝ)) := by
    have h1 : (n : ℝ) * Real.log 4 ≤ Real.log (D / (ε : ℝ)) + Real.log 4 := by
      have := (lt_div_iff₀ hlog4).mp
        (by linarith : (n : ℝ) - 1 < Real.log (D / (ε : ℝ)) / Real.log 4)
      linarith
    calc (4 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 4) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (Real.log (D / (ε : ℝ)) + Real.log 4) := Real.exp_le_exp.mpr h1
      _ = 4 * (D / (ε : ℝ)) := by
          rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]; ring
  have hrad : Real.toNNReal ((1 / 4 : ℝ) ^ n * D) ≤ ε := by
    rw [Real.toNNReal_le_iff_le_coe]
    have hmul := mul_le_mul_of_nonneg_right h4n_ge (NNReal.coe_nonneg ε)
    rw [div_mul_cancel₀ _ (NNReal.coe_ne_zero.mpr hε0.ne')] at hmul
    have hpow : (1 / 4 : ℝ) ^ n * (4 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n]
  have h2n_le : ((2 : ℕ) ^ n : ℝ) ≤ (K : ℝ) * (ε : ℝ)⁻¹ ^ ((1 / 2 : ℝ≥0) : ℝ) := by
    have h2sq : ((2 : ℕ) ^ n : ℝ) = ((4 : ℝ) ^ n) ^ (1 / 2 : ℝ) := by
      calc ((2 : ℕ) ^ n : ℝ) = (2 : ℝ) ^ n := by norm_cast
        _ = ((2 : ℝ) ^ (2 : ℝ)) ^ ((n : ℝ) * (1 / 2 : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast 2 n]
            congr 1; ring
        _ = ((4 : ℝ) ^ n) ^ (1 / 2 : ℝ) := by
            rw [show (2 : ℝ) ^ (2 : ℝ) = (4 : ℝ) by norm_num, Real.rpow_mul (by norm_num),
              Real.rpow_natCast]
    rw [h2sq, Real.coe_toNNReal _ (by positivity)]
    have hpow_le : ((4 : ℝ) ^ n) ^ (1 / 2 : ℝ) ≤ (4 * D * (ε : ℝ)⁻¹) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity)
        (by linarith [show 4 * (D / (ε : ℝ)) = 4 * D * (ε : ℝ)⁻¹ by ring])
        (by norm_num)
    have hmul_rpow := Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * D)
      (inv_nonneg.mpr hε0.le) (z := (1 / 2 : ℝ))
    exact hpow_le.trans_eq (by simpa using hmul_rpow)
  refine (ENat.toENNReal_mono (Metric.coveringNumber_anti hrad)).trans ((hstep_cover n).trans ?_)
  have hreal' : (((2 : ℕ) ^ n : ℝ≥0) : ℝ≥0∞) ≤
      ((K * ε⁻¹ ^ ((1 / 2 : ℝ≥0) : ℝ) : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast h2n_le
  simpa using hreal'

private def l2BranchCoord : ∀ n : ℕ, (Fin n → Fin 2) → ℕ
  | 0, _ => 0
  | n + 1, w =>
    let k := l2BranchCoord n (Fin.tail w)
    if k = 0 then (if w 0 = 0 then 3 else 4)
    else (if w 0 = 0 then 2 * k - 1 else 2 * k)

private lemma l2BranchCoord_spec_range :
    ∀ (n : ℕ) (w : Fin n → Fin 2),
      (n = 0 ∧ l2BranchCoord n w = 0) ∨ (1 ≤ n ∧ 3 ≤ l2BranchCoord n w)
  | 0, _ => Or.inl ⟨rfl, rfl⟩
  | n + 1, w => by
    right; refine ⟨by omega, ?_⟩
    rcases l2BranchCoord_spec_range n (Fin.tail w) with ⟨_, hk0⟩ | ⟨_, hk3⟩
    · dsimp [l2BranchCoord]; rw [hk0]; split_ifs <;> omega
    · dsimp [l2BranchCoord]
      have hk_ne : l2BranchCoord n (Fin.tail w) ≠ 0 := by omega
      simp only [hk_ne, ↓reduceIte]; split_ifs <;> omega

private lemma l2BranchCoord_injective (n : ℕ) : Function.Injective (l2BranchCoord n) := by
  induction n with
  | zero => intro w₁ w₂ _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro w₁ w₂ heq
    dsimp [l2BranchCoord] at heq
    set k₁ := l2BranchCoord n (Fin.tail w₁)
    set k₂ := l2BranchCoord n (Fin.tail w₂)
    rcases l2BranchCoord_spec_range n (Fin.tail w₁) with ⟨_, hk₁0⟩ | ⟨_, hk₁3⟩ <;>
      rcases l2BranchCoord_spec_range n (Fin.tail w₂) with ⟨_, hk₂0⟩ | ⟨_, hk₂3⟩
    · change k₁ = 0 at hk₁0
      change k₂ = 0 at hk₂0
      simp only [hk₁0, hk₂0, ↓reduceIte] at heq
      have h0 : w₁ 0 = w₂ 0 := by
        split_ifs at heq with h1 h2 h2
        · exact h1.trans h2.symm
        · omega
        · omega
        · rcases Fin.exists_fin_two.mp ⟨w₁ 0, rfl⟩ with a | a <;>
            rcases Fin.exists_fin_two.mp ⟨w₂ 0, rfl⟩ with b | b <;> simp_all
      have ht := ih (hk₁0.trans hk₂0.symm)
      funext i; refine Fin.cases h0 (fun j ↦ congrFun ht j) i
    · have hk₂_ne : k₂ ≠ 0 := by omega
      simp only [hk₂_ne, ↓reduceIte] at heq
      split_ifs at heq <;> omega
    · have hk₁_ne : k₁ ≠ 0 := by omega
      simp only [hk₁_ne, ↓reduceIte] at heq
      split_ifs at heq <;> omega
    · have hk₁_ne : k₁ ≠ 0 := by omega
      have hk₂_ne : k₂ ≠ 0 := by omega
      simp only [hk₁_ne, hk₂_ne, ↓reduceIte] at heq
      split_ifs at heq with h1 h2 h2
      · have ht := ih (by omega : k₁ = k₂)
        funext i; refine Fin.cases (h1.trans h2.symm) (fun j ↦ congrFun ht j) i
      · omega
      · omega
      · have h0 : w₁ 0 = w₂ 0 := by
          rcases Fin.exists_fin_two.mp ⟨w₁ 0, rfl⟩ with a | a <;>
            rcases Fin.exists_fin_two.mp ⟨w₂ 0, rfl⟩ with b | b <;> simp_all
        have ht := ih (by omega : k₁ = k₂)
        funext i; refine Fin.cases h0 (fun j ↦ congrFun ht j) i

private noncomputable def l2BranchPoint : ∀ n : ℕ, (Fin n → Fin 2) → L2Nat
  | 0, _ => lp.single 2 0 1
  | n + 1, w => l2CounterexampleMap (w 0) (l2BranchPoint n (Fin.tail w))

private lemma l2BranchPoint_mem_inhomAttractor :
    ∀ (n : ℕ) (w : Fin n → Fin 2),
      l2BranchPoint n w ∈ (coordInhomAttractor isHyperbolicIFSWith_l2CounterexampleMap
        l2CounterexampleCondensation : Set L2Nat)
  | 0, _ => by
    rw [← coordInhomOp_coordInhomAttractor isHyperbolicIFSWith_l2CounterexampleMap
      l2CounterexampleCondensation, coe_coordInhomOp]
    exact Or.inl (by simp [l2BranchPoint])
  | n + 1, w => by
    rw [← coordInhomOp_coordInhomAttractor isHyperbolicIFSWith_l2CounterexampleMap
      l2CounterexampleCondensation, coe_coordInhomOp]
    exact Or.inr (mem_iUnion.mpr ⟨w 0, mem_image_of_mem _
      (l2BranchPoint_mem_inhomAttractor n (Fin.tail w))⟩)

private lemma l2BranchPoint_spec :
    ∀ (n : ℕ) (w : Fin n → Fin 2),
      l2BranchPoint n w (l2BranchCoord n w) = (1 / 2 : ℝ) ^ n ∧
        ∀ m : ℕ, 3 ≤ m → m ≠ l2BranchCoord n w → l2BranchPoint n w m = 0
  | 0, w => by
    refine ⟨by simp [l2BranchPoint, l2BranchCoord, lp.single_apply], fun m hm _ ↦ ?_⟩
    simp [l2BranchPoint, lp.single_apply, show 0 ≠ m by omega]
  | n + 1, w => by
    obtain ⟨ih_val, ih_zero⟩ := l2BranchPoint_spec n (Fin.tail w)
    have hk_cases := l2BranchCoord_spec_range n (Fin.tail w)
    refine ⟨?_, ?_⟩
    · dsimp [l2BranchPoint, l2BranchCoord]
      set k := l2BranchCoord n (Fin.tail w)
      rcases hk_cases with ⟨_, hk0⟩ | ⟨_, hk3⟩
      · simp only [hk0, ↓reduceIte]
        split_ifs with hw0
        · rw [l2CounterexampleMap_apply, l2RawMap_three, hw0]
          simp only [Fin.val_zero, ↓reduceIte, ← hk0, ih_val, pow_succ']
        · have hw1 : (w 0).1 = 1 := by
            rcases Fin.exists_fin_two.mp ⟨w 0, rfl⟩ with h | h
            · exact absurd h hw0
            · simp [h]
          rw [l2CounterexampleMap_apply, l2RawMap_four, hw1]
          simp only [↓reduceIte, ← hk0, ih_val, pow_succ']
      · have hk_ne : k ≠ 0 := by omega
        simp only [hk_ne, ↓reduceIte]
        obtain ⟨r, hk_eq⟩ : ∃ r, k = r + 3 := ⟨k - 3, by omega⟩
        split_ifs with hw0
        · have hidx : 2 * k - 1 = 2 * r + 5 := by omega
          rw [hidx, l2CounterexampleMap_apply, l2RawMap_odd_ge_five, hw0]
          have hr3 : r + 3 = k := hk_eq.symm
          rw [hr3]
          simp only [Fin.val_zero, ↓reduceIte, ih_val, pow_succ']
        · have hw1 : (w 0).1 = 1 := by
            rcases Fin.exists_fin_two.mp ⟨w 0, rfl⟩ with h | h
            · exact absurd h hw0
            · simp [h]
          have hidx : 2 * k = 2 * r + 6 := by omega
          rw [hidx, l2CounterexampleMap_apply, l2RawMap_even_ge_six, hw1]
          have hr3 : r + 3 = k := hk_eq.symm
          rw [hr3]
          simp only [↓reduceIte, ih_val, pow_succ']
    · intro m hm3 hne
      dsimp [l2BranchPoint, l2BranchCoord] at hne ⊢
      set k := l2BranchCoord n (Fin.tail w)
      rcases m with _ | _ | _ | _ | _ | t
      · omega
      · omega
      · omega
      · rw [l2CounterexampleMap_apply, l2RawMap_three]
        split_ifs with hw0
        · have hk_ne0 : k ≠ 0 := by
            intro hk0
            have hw0' : w 0 = 0 := Fin.ext hw0
            simp only [hk0, hw0', ↓reduceIte] at hne
            exact hne trivial
          have htail0 : l2BranchPoint n (Fin.tail w) 0 = 0 := by
            rcases hk_cases with ⟨_, hk0⟩ | ⟨hn1, _⟩
            · exact absurd hk0 hk_ne0
            · cases n with
              | zero => omega
              | succ n' => exact l2CounterexampleMap_zero_coord _ _
          simp [htail0]
        · rfl
      · rw [l2CounterexampleMap_apply, l2RawMap_four]
        split_ifs with hw1
        · have hw_ne0 : w 0 ≠ 0 := by intro h; simp [h] at hw1
          have hk_ne0 : k ≠ 0 := by
            intro hk0
            simp only [hk0, hw_ne0, ↓reduceIte] at hne
            exact hne trivial
          have htail0 : l2BranchPoint n (Fin.tail w) 0 = 0 := by
            rcases hk_cases with ⟨_, hk0⟩ | ⟨hn1, _⟩
            · exact absurd hk0 hk_ne0
            · cases n with
              | zero => omega
              | succ n' => exact l2CounterexampleMap_zero_coord _ _
          simp [htail0]
        · rfl
      · rw [l2CounterexampleMap_apply, l2RawMap, l2SeqMap_add_five]
        change (if t % 2 = (w 0).1 then (1 / 2 : ℝ) * l2BranchPoint n (Fin.tail w) (t / 2 + 3)
          else 0) = 0
        split_ifs with hmod
        · have ht_ne : t / 2 + 3 ≠ k := by
            intro heq; apply hne
            rcases hk_cases with ⟨_, hk0⟩ | ⟨_, hk3⟩
            · omega
            · have hk_ne : k ≠ 0 := by omega
              simp only [hk_ne, ↓reduceIte]
              split_ifs with hw0
              · have hmod0 : t % 2 = 0 := by rw [hw0, Fin.val_zero] at hmod; exact hmod
                omega
              · have hmod1 : t % 2 = 1 := by
                  have hw1 : (w 0).1 = 1 := by
                    rcases Fin.exists_fin_two.mp ⟨w 0, rfl⟩ with h | h
                    · exact absurd h hw0
                    · simp [h]
                  rw [hw1] at hmod; exact hmod
                omega
          rw [ih_zero (t / 2 + 3) (by omega) ht_ne, mul_zero]
        · rfl

private lemma l2BranchCoord_ge_three {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin 2) :
    3 ≤ l2BranchCoord n w := by
  rcases l2BranchCoord_spec_range n w with ⟨hn0, _⟩ | ⟨_, hk3⟩
  · omega
  · exact hk3

private lemma dist_l2BranchPoint_ge {n : ℕ} (hn : 1 ≤ n) {w₁ w₂ : Fin n → Fin 2} (hne : w₁ ≠ w₂) :
    Real.sqrt 2 * (1 / 2 : ℝ) ^ n ≤ dist (l2BranchPoint n w₁) (l2BranchPoint n w₂) := by
  let m₁ := l2BranchCoord n w₁
  let m₂ := l2BranchCoord n w₂
  have hm_ne : m₁ ≠ m₂ := fun h ↦ hne (l2BranchCoord_injective n h)
  obtain ⟨hv₁, hz₁⟩ := l2BranchPoint_spec n w₁
  obtain ⟨hv₂, hz₂⟩ := l2BranchPoint_spec n w₂
  have hm₁_val : l2BranchPoint n w₁ m₁ - l2BranchPoint n w₂ m₁ = (1 / 2 : ℝ) ^ n := by
    rw [hv₁, hz₂ m₁ (l2BranchCoord_ge_three hn w₁) hm_ne, sub_zero]
  have hm₂_val : l2BranchPoint n w₁ m₂ - l2BranchPoint n w₂ m₂ = -((1 / 2 : ℝ) ^ n) := by
    rw [hz₁ m₂ (l2BranchCoord_ge_three hn w₂) hm_ne.symm, hv₂, zero_sub]
  let d := l2BranchPoint n w₁ - l2BranchPoint n w₂
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hd_sum : Summable (fun m ↦ ‖d m‖ ^ (2 : ℝ)) := by
    simpa using (memℓp_gen_iff (p := 2) hp2).mp (lp.memℓp d)
  have htwo_le : ‖d m₁‖ ^ (2 : ℝ) + ‖d m₂‖ ^ (2 : ℝ) ≤ ∑' m, ‖d m‖ ^ (2 : ℝ) := by
    have hfin := hd_sum.sum_le_tsum ({m₁, m₂} : Finset ℕ) fun m _ ↦
      Real.rpow_nonneg (norm_nonneg _) _
    rwa [Finset.sum_pair hm_ne] at hfin
  have hnorm_rpow := lp.norm_rpow_eq_tsum hp2 d
  have hsq_ge : 2 * ((1 / 2 : ℝ) ^ n) ^ 2 ≤ ‖d‖ ^ 2 := by
    have h1 : ‖d m₁‖ = (1 / 2 : ℝ) ^ n := by
      change ‖l2BranchPoint n w₁ m₁ - l2BranchPoint n w₂ m₁‖ = _
      rw [hm₁_val, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖d m₂‖ = (1 / 2 : ℝ) ^ n := by
      change ‖l2BranchPoint n w₁ m₂ - l2BranchPoint n w₂ m₂‖ = _
      rw [hm₂_val, norm_neg, Real.norm_of_nonneg (by positivity)]
    have hrpow_le : 2 * ((1 / 2 : ℝ) ^ n) ^ (2 : ℝ) ≤ ‖d‖ ^ (2 : ℝ) := by
      simp only [ENNReal.toReal_ofNat] at hnorm_rpow
      rw [h1, h2] at htwo_le
      rw [hnorm_rpow]; linarith
    rw [Real.rpow_two, Real.rpow_two] at hrpow_le; linarith
  rw [dist_eq_norm]
  have hsq_lhs : (Real.sqrt 2 * (1 / 2 : ℝ) ^ n) ^ 2 = 2 * ((1 / 2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [norm_nonneg d, Real.sqrt_nonneg 2, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

/-- The inhomogeneous attractor $F_C \subset \ell^2(\mathbb{N})$ has upper box dimension at least
$1$. -/
theorem one_le_upperBoxDim_l2Counterexample_inhomAttractor :
    (1 : ℝ≥0∞) ≤ Metric.upperBoxDim
      (coordInhomAttractor isHyperbolicIFSWith_l2CounterexampleMap
        l2CounterexampleCondensation : Set L2Nat) := by
  let FC : Set L2Nat := coordInhomAttractor isHyperbolicIFSWith_l2CounterexampleMap
    l2CounterexampleCondensation
  rw [Metric.upperBoxDim_def]
  refine le_iInf₂ fun s ⟨C₀, hbox⟩ ↦ ?_
  rw [Metric.hasBoxScaling_iff] at hbox
  rw [ENNReal.one_le_coe_iff]
  by_contra hs_lt
  push Not at hs_lt
  have hcard_le : ∀ n : ℕ, 1 ≤ n →
      (((2 : ℕ) ^ n : ℝ≥0) : ℝ≥0∞) ≤
        ((C₀ * ((1 / 2 : ℝ≥0) ^ (n + 1))⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) := by
    intro n hn
    let ε : ℝ≥0 := (1 / 2 : ℝ≥0) ^ (n + 1)
    have hε0 : 0 < ε := pow_pos (by norm_num) _
    have hε1 : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hcov_ge : ((2 : ℕ) ^ n : ℕ∞) ≤ Metric.coveringNumber ε FC := by
      rw [Metric.coveringNumber]
      refine le_iInf₂ fun T _ ↦ le_iInf fun hT ↦ ?_
      rw [Metric.isCover_iff_subset_iUnion_closedBall] at hT
      have hmem : ∀ w : Fin n → Fin 2, ∃ y ∈ T,
          dist (l2BranchPoint n w) y ≤ (ε : ℝ) := fun w ↦ by
        simpa only [mem_iUnion, Metric.mem_closedBall, exists_prop] using
          hT (l2BranchPoint_mem_inhomAttractor n w)
      choose f hfT hfdist using hmem
      have hfinj : Function.Injective f := by
        intro w₁ w₂ hfeq
        by_contra hwne
        have hdist := dist_l2BranchPoint_ge hn hwne
        have htri : dist (l2BranchPoint n w₁) (l2BranchPoint n w₂) ≤
            (ε : ℝ) + (ε : ℝ) := by
          calc dist (l2BranchPoint n w₁) (l2BranchPoint n w₂)
              ≤ dist (l2BranchPoint n w₁) (f w₁) + dist (f w₁) (l2BranchPoint n w₂) :=
                dist_triangle _ _ _
            _ = dist (l2BranchPoint n w₁) (f w₁) + dist (l2BranchPoint n w₂) (f w₂) :=
                congrArg (dist (l2BranchPoint n w₁) (f w₁) + ·) (by rw [hfeq, dist_comm])
            _ ≤ (ε : ℝ) + (ε : ℝ) := add_le_add (hfdist w₁) (hfdist w₂)
        have hε_val : (ε : ℝ) = (1 / 2 : ℝ) ^ (n + 1) := by simp [ε]
        have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
        have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        have h2ε : (ε : ℝ) + (ε : ℝ) = (1 / 2 : ℝ) ^ n := by rw [hε_val, pow_succ']; ring
        nlinarith
      have hcard : (2 : ℕ∞) ^ n ≤ T.encard := by
        have hsub : Set.range f ⊆ T := by rintro _ ⟨w, rfl⟩; exact hfT w
        have h1 : (2 : ℕ∞) ^ n = (Set.range f).encard := by
          symm
          rw [hfinj.encard_range, ENat.card_eq_coe_fintype_card]
          simp
        exact h1.trans_le (encard_mono hsub)
      simpa using hcard
    have hcov_ge' : (((2 : ℕ) ^ n : ℝ≥0) : ℝ≥0∞) ≤ (Metric.coveringNumber ε FC : ℝ≥0∞) := by
      simpa using ENat.toENNReal_mono hcov_ge
    exact hcov_ge'.trans (hbox.2 hε0 hε1)
  have h2s_lt : (2 : ℝ) ^ (s : ℝ) < 2 := by
    conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by exact_mod_cast hs_lt)
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by norm_num))
    ((div_lt_one (by norm_num)).mpr h2s_lt)
  have hconst_pos : 0 < (C₀ : ℝ) * (2 : ℝ) ^ (s : ℝ) + 1 := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend
    (1 / ((C₀ : ℝ) * (2 : ℝ) ^ (s : ℝ) + 1)) (by positivity)
  let n := max 1 N₀
  have hreal : ((2 : ℕ) ^ n : ℝ≥0) ≤ C₀ * ((1 / 2 : ℝ≥0) ^ (n + 1))⁻¹ ^ (s : ℝ) :=
    ENNReal.coe_le_coe.mp (hcard_le n (le_max_left 1 N₀))
  have hreal' : (2 : ℝ) ^ n ≤ (C₀ : ℝ) * (2 : ℝ) ^ (s : ℝ) * ((2 : ℝ) ^ (s : ℝ)) ^ n := by
    have hinv : (((1 / 2 : ℝ≥0) ^ (n + 1))⁻¹ : ℝ) = (2 : ℝ) ^ (n + 1) := by
      simp [one_div, inv_inv]
    have hrpow : ((2 : ℝ) ^ (n + 1)) ^ (s : ℝ) = (2 : ℝ) ^ (s : ℝ) * ((2 : ℝ) ^ (s : ℝ)) ^ n := by
      rw [pow_succ', ← Real.rpow_natCast (2 : ℝ) n,
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ) (s : ℝ),
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hcoe : ((2 : ℕ) ^ n : ℝ) = (2 : ℝ) ^ n := by norm_cast
    rw [← hcoe]
    calc ((2 : ℕ) ^ n : ℝ)
        ≤ ((C₀ * ((1 / 2 : ℝ≥0) ^ (n + 1))⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) := by exact_mod_cast hreal
      _ = (C₀ : ℝ) * ((2 : ℝ) ^ (n + 1)) ^ (s : ℝ) := by
          simp [NNReal.coe_mul, NNReal.coe_rpow]
      _ = (C₀ : ℝ) * (2 : ℝ) ^ (s : ℝ) * ((2 : ℝ) ^ (s : ℝ)) ^ n := by rw [hrpow]; ring
  have hdiv2 : 1 ≤ ((C₀ : ℝ) * (2 : ℝ) ^ (s : ℝ)) * (((2 : ℝ) ^ (s : ℝ)) / 2) ^ n := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_pow, mul_div_assoc', le_div_iff₀ h2pos]; linarith
  have hsmall := hN₀ n (le_max_right 1 N₀)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by positivity) n)] at hsmall
  have hlt1 : ((C₀ : ℝ) * (2 : ℝ) ^ (s : ℝ)) * (((2 : ℝ) ^ (s : ℝ)) / 2) ^ n < 1 := by
    calc ((C₀ : ℝ) * (2 : ℝ) ^ (s : ℝ)) * (((2 : ℝ) ^ (s : ℝ)) / 2) ^ n
        ≤ ((C₀ : ℝ) * (2 : ℝ) ^ (s : ℝ) + 1) * (((2 : ℝ) ^ (s : ℝ)) / 2) ^ n :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by positivity) n)
      _ < ((C₀ : ℝ) * (2 : ℝ) ^ (s : ℝ) + 1) * (1 / ((C₀ : ℝ) * (2 : ℝ) ^ (s : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hsmall hconst_pos
      _ = 1 := mul_one_div_cancel hconst_pos.ne'
  linarith

/-- **Erratum Counterexample (`arXiv:2603.12890v1`, Section 4, Theorem `dotinha`, Part 2)**:
without finite-dimensional Euclidean similarity structure, the upper box dimension bound
$\overline{\dim}_B F_C \le \sum_{k=1}^m \max\{\overline{\dim}_B F_k, \overline{\dim}_B C_k\}$ fails
even for $m = 1$ on the complete metric space $\ell^2(\mathbb{N})$ with pairwise disjoint
inhomogeneous branches: here $\max\{\overline{\dim}_B F_\emptyset, \overline{\dim}_B C\} \le 1/2$,
whereas $1 \le \overline{\dim}_B F_C$. -/
theorem erratum_inhom_upperBoxDim_l2_counterexample :
    (Pairwise fun i j : Fin 3 ↦
      Disjoint
        (coordInhomBranchSet l2CounterexampleMap l2CounterexampleCondensation i
          (coordInhomAttractor isHyperbolicIFSWith_l2CounterexampleMap
            l2CounterexampleCondensation : Set L2Nat))
        (coordInhomBranchSet l2CounterexampleMap l2CounterexampleCondensation j
          (coordInhomAttractor isHyperbolicIFSWith_l2CounterexampleMap
            l2CounterexampleCondensation : Set L2Nat))) ∧
      max (Metric.upperBoxDim (isHyperbolicIFSWith_l2CounterexampleMap.attractor : Set L2Nat))
          (Metric.upperBoxDim (l2CounterexampleCondensation : Set L2Nat)) ≤ (1 / 2 : ℝ≥0) ∧
      (1 : ℝ≥0∞) ≤ Metric.upperBoxDim
        (coordInhomAttractor isHyperbolicIFSWith_l2CounterexampleMap
          l2CounterexampleCondensation : Set L2Nat) := by
  refine ⟨pairwise_disjoint_l2Counterexample_branches, ?_,
    one_le_upperBoxDim_l2Counterexample_inhomAttractor⟩
  rw [upperBoxDim_l2Counterexample_condensation_eq_zero, max_eq_left zero_le]
  exact upperBoxDim_l2Counterexample_attractor_le_half

end L2Counterexample

end Papers.arxiv_2603_12890
