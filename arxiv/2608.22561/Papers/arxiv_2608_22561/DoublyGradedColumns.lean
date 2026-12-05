module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez-Aíza, "Young-lattice
   diagonals and a doubly graded multiple-zeta decomposition of $e^γ$", arXiv:2608.22561 (v1),
   https://arxiv.org/abs/2608.22561v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2608_22561.Defs
public import Papers.arxiv_2608_22561.PartitionDecomposition
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Papers.arxiv_2608_22561.AnalyticTools

/-!
# Doubly Graded Generating Function, Column Sums, and Total Mass $e^\gamma$

Formalizes Sections 5–6 of `arXiv:2608.22561v1`, *Young-lattice diagonals and a doubly graded
multiple-zeta decomposition of $e^\gamma$* by Ricardo Gómez-Aíza:

* Closed-form exponential representation of $B_q(u)$, locally uniform infinite-product
  convergence and separate holomorphicity of $\mathscr{H}(u, y) = \prod_{q \ge 1} (1 + y B_q(u))$,
  and the specializations $\mathscr{H}(u, 1) = \mathcal{H}(u)$ and
  $\mathscr{H}(1, y) = \prod_{q \ge 1} (1 + y b_q)$.
* Doubly graded triangular decomposition $C_{r,d} = \sum_{\nu \vdash r-1, \ell(\nu) = d} C_\nu$,
  strict positivity for $1 \le d \le r - 1$, row sums $C_r = \sum_{d=1}^{r-1} C_{r,d}$, first
  column identity $C_{r,1} = \rho_r$, and the concrete $r = 5$ array check.
* Positivity and summability of $b_q = B_q(1)$, summability of every column of $(C_{r,d})$, and
  identification of the column mass $S_d$ with $[y^d]\mathscr{H}(1, y)$ and with the $d$-th
  elementary symmetric series $\sum_{1 \le q_1 < \dots < q_d} b_{q_1} \cdots b_{q_d}$.
* Direct evaluation $\mathscr{H}(1, 1) = e^\gamma$ via harmonic numbers and the Euler–Mascheroni
  limit, yielding $\sum_{d \ge 0} S_d = e^\gamma$ and the matching row and column decompositions
  of $e^\gamma$.

## Main declarations

* `B_fun_eq_div`, `hasProdLocallyUniformlyOn_Hscr`, `differentiable_Hscr_left`,
  `differentiable_Hscr_right`, `Hscr_eval_one_right`, `Hscr_eval_one_left`.
* `taylorCoeff_u_Hscr_eq_sum`, `C_rd_eq_sum_C_nu`, `C_rd_eq_sum_C_nu_of_le`,
  `C_rd_eq_zero_of_lt`, `C_rd_pos`, `C_rd_nonneg`, `C_const_eq_sum_C_rd`,
  `C_rd_one_eq_rho_hook`.
* `C_rd_five_one`, `C_rd_five_two`, `C_rd_five_three`, `C_rd_five_four`,
  `C_const_five_eq_sum_C_rd`.
* `b_seq_pos`, `summable_b_seq`, `summable_C_rd_col`, `S_col_eq_taylor_y`,
  `S_col_eq_tsum_strictMono`, `S_col_pos`, `S_col_one_eq`, `S_col_one_eq_tsum_rho_hook`.
* `Hscr_one_one_eq_exp_eulerMascheroni`, `summable_S_col`, `tsum_S_col_eq_exp_eulerMascheroni`,
  `exp_eulerMascheroni_eq_array_col`, `summable_C_const`, `exp_eulerMascheroni_eq_row_sum`,
  `exp_eulerMascheroni_eq_one_add_tsum_C_const`.

## Source correspondence

Compiled from `GomezYoungLattice.tex` (`arXiv:2608.22561v1`),
lines 1470–1936.

## Formalization Notes

None.
-/

public section

open Filter Finset Metric Set
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2608_22561

section DoublyGradedProduct

private lemma summable_inv_add_one_sq : Summable fun q : ℕ ↦ (1 : ℝ) / ((q : ℝ) + 1) ^ 2 :=
  ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
    fun _ ↦ by push_cast; rfl

private lemma a_coeff_mul_pow_le {r : ℝ} (hr : 0 ≤ r) (q k : ℕ) :
    |a_coeff (k + 1) (q + 1)| * r ^ (k + 1) ≤
      (1 / ((q : ℝ) + 1) ^ 2) * (r ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
  rw [abs_of_pos (a_coeff_pos (by omega)), a_coeff_def]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have hpow : (q : ℝ) + 1 ≤ ((q : ℝ) + 1) ^ (k + 1) := le_self_pow₀ hq1 (by omega)
  have hq2 : (q : ℝ) + 1 ≤ (q : ℝ) + 2 := by linarith
  have hfac : ((k + 1).factorial : ℝ) ≤ ((k + 1 + 1).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ (k + 1)))
  have hden : ((k + 1).factorial : ℝ) * ((q : ℝ) + 1) ^ 2 ≤
      ((k + 1 + 1).factorial : ℝ) * ((q : ℝ) + 1) ^ (k + 1) * ((q : ℝ) + 2) := by
    rw [sq, ← mul_assoc]; gcongr
  rw [show ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 by push_cast; rfl,
    show (q : ℝ) + 1 + 1 = (q : ℝ) + 2 by ring]
  calc
    1 / (((k + 1 + 1).factorial : ℝ) * ((q : ℝ) + 1) ^ (k + 1) * ((q : ℝ) + 2)) * r ^ (k + 1)
      = r ^ (k + 1) /
          (((k + 1 + 1).factorial : ℝ) * ((q : ℝ) + 1) ^ (k + 1) * ((q : ℝ) + 2)) := by ring
    _ ≤ r ^ (k + 1) / (((k + 1).factorial : ℝ) * ((q : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_left (pow_nonneg hr _) (by positivity) hden
    _ = (1 / ((q : ℝ) + 1) ^ 2) * (r ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv, one_div]; ring

private lemma summable_a_coeff_pow {r : ℝ} (hr : 0 ≤ r) (q : ℕ) :
    Summable fun k : ℕ ↦ |a_coeff (k + 1) (q + 1)| * r ^ (k + 1) :=
  (((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial r)).mul_left
    (1 / ((q : ℝ) + 1) ^ 2)).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr _)) (a_coeff_mul_pow_le hr q)

private lemma tsum_a_coeff_pow_le {r : ℝ} (hr : 0 ≤ r) (q : ℕ) :
    ∑' k : ℕ, |a_coeff (k + 1) (q + 1)| * r ^ (k + 1) ≤
      Real.exp r * (1 / ((q : ℝ) + 1) ^ 2) := by
  have hexp0 := Real.summable_pow_div_factorial r
  have hexp1 : Summable fun k : ℕ ↦ r ^ (k + 1) / ((k + 1).factorial : ℝ) :=
    (summable_nat_add_iff 1).mpr hexp0
  have htsum_le : ∑' k : ℕ, r ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp r := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; dsimp only; rw [hexp0.tsum_eq_zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; linarith
  calc
    ∑' k : ℕ, |a_coeff (k + 1) (q + 1)| * r ^ (k + 1)
      ≤ ∑' k : ℕ, (1 / ((q : ℝ) + 1) ^ 2) * (r ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
        (summable_a_coeff_pow hr q).tsum_le_tsum (a_coeff_mul_pow_le hr q) (hexp1.mul_left _)
    _ = (1 / ((q : ℝ) + 1) ^ 2) * ∑' k : ℕ, r ^ (k + 1) / ((k + 1).factorial : ℝ) := tsum_mul_left
    _ ≤ (1 / ((q : ℝ) + 1) ^ 2) * Real.exp r :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = Real.exp r * (1 / ((q : ℝ) + 1) ^ 2) := mul_comm _ _

private lemma norm_B_fun_le {r : ℝ} (hr : 0 ≤ r) (q : ℕ) {u : ℂ} (hu : ‖u‖ ≤ r) :
    ‖B_fun (q + 1) u‖ ≤ Real.exp r * (1 / ((q : ℝ) + 1) ^ 2) := by
  rw [B_fun_def]
  have hterm_le : ∀ k : ℕ, ‖(a_coeff (k + 1) (q + 1) : ℂ) * u ^ (k + 1)‖ ≤
      |a_coeff (k + 1) (q + 1)| * r ^ (k + 1) := fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu _) (abs_nonneg _)
  have hsum_norm : Summable fun k : ℕ ↦ ‖(a_coeff (k + 1) (q + 1) : ℂ) * u ^ (k + 1)‖ :=
    (summable_a_coeff_pow hr q).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm_le (summable_a_coeff_pow hr q)).trans
      (tsum_a_coeff_pow_le hr q))

/-- Closed-form representation $B_q(u) = \frac{q(e^{u/q} - 1) - u}{u(q + 1)}$ for $q \ge 1$ and
$u \neq 0$. -/
theorem B_fun_eq_div {q : ℕ} (hq : 1 ≤ q) {u : ℂ} (hu : u ≠ 0) :
    B_fun q u = ((q : ℂ) * (Complex.exp (u / (q : ℂ)) - 1) - u) / (u * ((q : ℂ) + 1)) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have hfac := hcalFactor_eq_one_add_tsum hq u
  rw [← B_fun_def q u, phi_eq_div hq hu] at hfac
  have hsub : B_fun q u =
      ((q : ℂ) / ((q : ℂ) + 1)) * (1 + (Complex.exp (u / (q : ℂ)) - 1) / u) - 1 := by
    linear_combination hfac.symm
  rw [hsub]; field_simp [hq0, hq1, hu]; ring

/-- Each factor $B_{q+1} : \mathbb{C} \to \mathbb{C}$ is an entire function. -/
theorem differentiable_B_fun_succ (q : ℕ) : Differentiable ℂ (B_fun (q + 1)) := by
  let c : ℕ → ℂ := fun k ↦ if k = 0 then 0 else (a_coeff k (q + 1) : ℂ)
  have hc : ∀ r : ℝ, 0 < r → Summable fun k : ℕ ↦ ‖c k‖ * r ^ k := fun r hr ↦ by
    rw [← summable_nat_add_iff 1]
    exact (summable_a_coeff_pow hr.le q).congr fun k ↦ by simp [c, Complex.norm_real]
  have heq : B_fun (q + 1) = fun u : ℂ ↦ ∑' k : ℕ, c k * u ^ k := by
    ext u; rw [B_fun_def]
    have hsum_u : Summable fun k : ℕ ↦ c k * u ^ k := by
      refine ((hc (‖u‖ + 1) (by positivity)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun k ↦ ?_).of_norm
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg u) (by linarith) k) (norm_nonneg _)
    rw [hsum_u.tsum_eq_zero_add]; simp [c]
  rw [heq]; exact differentiable_tsum_pow_of_summable hc

/-- Normal / locally uniform convergence of the doubly graded infinite product
$\mathscr{H}(u, y) = \prod_{q \ge 1} (1 + y B_q(u))$ on $\mathbb{C} \times \mathbb{C}$. -/
theorem hasProdLocallyUniformlyOn_Hscr :
    HasProdLocallyUniformlyOn (fun q (p : ℂ × ℂ) ↦ 1 + p.2 * B_fun (q + 1) p.1)
      (fun p ↦ Hscr p.1 p.2) Set.univ := by
  have hcts : ∀ q : ℕ, ContinuousOn (fun p : ℂ × ℂ ↦ p.2 * B_fun (q + 1) p.1) Set.univ :=
    fun q ↦ (continuous_snd.mul
      ((differentiable_B_fun_succ q).continuous.comp continuous_fst)).continuousOn
  have hprod := hasProdLocallyUniformlyOn_one_add_of_compact_bound isOpen_univ hcts
    fun K _ hK ↦ by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ × ℂ)
      let B := max R 0
      have hB : 0 ≤ B := le_max_right R 0
      refine ⟨fun q ↦ B * Real.exp B * (1 / ((q : ℝ) + 1) ^ 2),
        summable_inv_add_one_sq.mul_left (B * Real.exp B),
        Eventually.of_forall fun q p hp ↦ ?_⟩
      have hpB : ‖p‖ ≤ B := (mem_closedBall_zero_iff.mp (hR hp)).trans (le_max_left R 0)
      have hp1 : ‖p.1‖ ≤ B := (norm_fst_le p).trans hpB
      have hp2 : ‖p.2‖ ≤ B := (norm_snd_le p).trans hpB
      dsimp only
      rw [norm_mul, mul_assoc]
      exact mul_le_mul hp2 (norm_B_fun_le hB q hp1) (norm_nonneg _) hB
  simpa only [Hscr_def] using hprod

/-- For every fixed $y \in \mathbb{C}$, $u \mapsto \mathscr{H}(u, y)$ is entire. -/
theorem differentiable_Hscr_left (y : ℂ) : Differentiable ℂ (fun u ↦ Hscr u y) := by
  rw [← differentiableOn_univ]
  have hd := differentiableOn_tprod_one_add_of_compact_bound
    (f := fun q u ↦ y * B_fun (q + 1) u) isOpen_univ
    (fun q ↦ ((differentiable_B_fun_succ q).const_mul y).differentiableOn)
    fun K _ hK ↦ by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      let B := max R 0
      have hB : 0 ≤ B := le_max_right R 0
      refine ⟨fun q ↦ ‖y‖ * (Real.exp B * (1 / ((q : ℝ) + 1) ^ 2)),
        (summable_inv_add_one_sq.mul_left (Real.exp B)).mul_left ‖y‖,
        Eventually.of_forall fun q u hu ↦ ?_⟩
      have huB : ‖u‖ ≤ B := (mem_closedBall_zero_iff.mp (hR hu)).trans (le_max_left R 0)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_B_fun_le hB q huB) (norm_nonneg y)
  simpa only [Hscr_def] using hd

/-- For every fixed $u \in \mathbb{C}$, $y \mapsto \mathscr{H}(u, y)$ is entire. -/
theorem differentiable_Hscr_right (u : ℂ) : Differentiable ℂ (Hscr u) := by
  rw [← differentiableOn_univ]
  have hd := differentiableOn_tprod_one_add_of_compact_bound
    (f := fun q y ↦ y * B_fun (q + 1) u) isOpen_univ
    (fun q ↦ (differentiable_id.mul_const (B_fun (q + 1) u)).differentiableOn)
    fun K _ hK ↦ by
      obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      let B := max M 0
      have hB : 0 ≤ B := le_max_right M 0
      refine ⟨fun q ↦ B * (Real.exp ‖u‖ * (1 / ((q : ℝ) + 1) ^ 2)),
        (summable_inv_add_one_sq.mul_left (Real.exp ‖u‖)).mul_left B,
        Eventually.of_forall fun q y hy ↦ ?_⟩
      have hyB : ‖y‖ ≤ B := (mem_closedBall_zero_iff.mp (hM hy)).trans (le_max_left M 0)
      rw [norm_mul]
      exact mul_le_mul hyB (norm_B_fun_le (norm_nonneg u) q le_rfl) (norm_nonneg _) hB
  have heq : Hscr u = fun z ↦ ∏' q : ℕ, (1 + z * B_fun (q + 1) u) := funext (Hscr_def u)
  rwa [heq]

/-- Specializing $y = 1$ in $\mathscr{H}(u, y)$ recovers the one-variable generating function
$\mathcal{H}(u)$. -/
theorem Hscr_eval_one_right (u : ℂ) : Hscr u 1 = Hcal u := by
  rw [Hscr_def, Hcal_eq_tprod_one_add_ak]
  refine tprod_congr fun q ↦ ?_
  rw [one_mul, B_fun_def]

/-- Evaluating $B_q(u)$ at $u = 1$ yields $b_q$ for every $q \ge 1$. -/
theorem B_fun_one_eq_b_seq {q : ℕ} (hq : 1 ≤ q) : B_fun q 1 = (b_seq q : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have h1q : (1 : ℂ) + 1 / (q : ℂ) ≠ 0 := by
    have heq : (1 : ℂ) + 1 / (q : ℂ) = ((q : ℂ) + 1) / (q : ℂ) := by field_simp [hq0]
    rw [heq]
    exact div_ne_zero hq1 hq0
  rw [B_fun_eq_div hq one_ne_zero, b_seq_def]
  push_cast
  field_simp [hq0, hq1, h1q]
  ring

/-- Specializing $u = 1$ in $\mathscr{H}(u, y)$ gives $\prod_{q \ge 1} (1 + y b_q)$. -/
theorem Hscr_eval_one_left (y : ℂ) :
    Hscr 1 y = ∏' q : ℕ, (1 + y * (b_seq (q + 1) : ℂ)) := by
  rw [Hscr_def]
  refine tprod_congr fun q ↦ ?_
  rw [B_fun_one_eq_b_seq (by omega)]

end DoublyGradedProduct

section DoublyGradedTriangle

private lemma sum_posTuple_a_coeff_eq_sum_C_nu (m d : ℕ) :
    ∑ k ∈ posTupleFinset m d,
        ∑' q : {q : Fin d → ℕ // StrictMono q},
          ∏ i : Fin d, a_coeff (k i) (q.1 i + 1) =
      ∑ ν ∈ Finset.univ.filter (fun ν : m.Partition ↦ ν.parts.card = d), C_nu ν := by
  rw [sum_posTuple_by_partition
    (fun k ↦ ∑' q : {q : Fin d → ℕ // StrictMono q}, ∏ i : Fin d, a_coeff (k i) (q.1 i + 1))]
  have h1 :
      ∑ ν : {ν : m.Partition // ν.parts.card = d}, ∑ k ∈ permTupleFinset ν.1,
        ∑' q : {q : Fin d → ℕ // StrictMono q},
          ∏ i : Fin d, a_coeff (k (i.cast (by rw [Multiset.length_sort, ν.2]))) (q.1 i + 1) =
      ∑ ν : {ν : m.Partition // ν.parts.card = d}, C_nu ν.1 := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [C_nu_eq_sum_permTuple ν.1]
    exact Finset.sum_congr rfl fun k _ ↦
      tsum_strictMono_cast (F := fun a b ↦ a_coeff a (b + 1))
        (by rw [Multiset.length_sort, ν.2]) k
  rw [h1, ← Finset.sum_coe_sort (Finset.univ.filter fun ν : m.Partition ↦ ν.parts.card = d)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun ν ↦ by simp) _ _ fun _ ↦ rfl

/-- Extraction of $[u^m] \mathscr{H}(u, y)$ as a polynomial of degree at most $m$ in $y$ whose
coefficients collect $C_\nu$ by part count $\ell(\nu) = d$. -/
theorem taylorCoeff_u_Hscr_eq_sum (m : ℕ) (y : ℂ) :
    iteratedDeriv m (fun u ↦ Hscr u y) 0 / (m.factorial : ℂ) =
      ∑ d ∈ Finset.range (m + 1),
        (((∑ ν ∈ Finset.univ.filter (fun ν : m.Partition ↦ ν.parts.card = d),
          C_nu ν : ℝ) : ℂ)) * y ^ d := by
  have hH : (fun u : ℂ ↦ Hscr u y) =
      fun u : ℂ ↦ ∏' q : ℕ,
        (1 + ∑' k : ℕ, (y * (a_coeff (k + 1) (q + 1) : ℂ)) * u ^ (k + 1)) := by
    ext u
    rw [Hscr_def]
    refine tprod_congr fun q ↦ ?_
    rw [B_fun_def, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun k ↦ (mul_assoc _ _ _).symm
  have hc_sum : ∀ q : ℕ,
      Summable fun k : ℕ ↦ ‖y * (a_coeff (k + 1) (q + 1) : ℂ)‖ * (1 : ℝ) ^ (k + 1) := fun q ↦ by
    refine ((summable_a_coeff_pow zero_le_one q).mul_left ‖y‖).congr fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  have hc_le : ∀ q : ℕ,
      ∑' k : ℕ, ‖y * (a_coeff (k + 1) (q + 1) : ℂ)‖ * (1 : ℝ) ^ (k + 1) ≤
        ‖y‖ * (Real.exp 1 * (1 / ((q : ℝ) + 1) ^ 2)) := fun q ↦ by
    have heq : (fun k : ℕ ↦ ‖y * (a_coeff (k + 1) (q + 1) : ℂ)‖ * (1 : ℝ) ^ (k + 1)) =
        fun k : ℕ ↦ ‖y‖ * (|a_coeff (k + 1) (q + 1)| * (1 : ℝ) ^ (k + 1)) := by
      ext k; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    rw [heq, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_a_coeff_pow_le zero_le_one q) (norm_nonneg y)
  rw [hH, iteratedDeriv_tprod_one_add_tsum_pow
    (c := fun q k ↦ y * (a_coeff k (q + 1) : ℂ)) zero_lt_one
    ((summable_inv_add_one_sq.mul_left (Real.exp 1)).mul_left ‖y‖) hc_sum hc_le m]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hpull :
      ∑ k ∈ posTupleFinset m d,
        ∑' q : {q : Fin d → ℕ // StrictMono q},
          ∏ i : Fin d, (y * (a_coeff (k i) (q.1 i + 1) : ℂ)) =
      (((∑ k ∈ posTupleFinset m d,
        ∑' q : {q : Fin d → ℕ // StrictMono q},
          ∏ i : Fin d, a_coeff (k i) (q.1 i + 1) : ℝ) : ℂ)) * y ^ d := by
    have hinner : ∀ k ∈ posTupleFinset m d,
        (∑' q : {q : Fin d → ℕ // StrictMono q},
          ∏ i : Fin d, (y * (a_coeff (k i) (q.1 i + 1) : ℂ))) =
        y ^ d * ∑' q : {q : Fin d → ℕ // StrictMono q},
          ∏ i : Fin d, (a_coeff (k i) (q.1 i + 1) : ℂ) := fun k _ ↦ by
      rw [← tsum_mul_left]
      refine tsum_congr fun q ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, mul_comm (y ^ d) _]
    congr 1
    push_cast
    rfl
  rw [hpull, sum_posTuple_a_coeff_eq_sum_C_nu m d]

private lemma filter_parts_card_zero_eq_empty {m : ℕ} (hm : 1 ≤ m) :
    Finset.univ.filter (fun ν : m.Partition ↦ ν.parts.card = 0) = ∅ := by
  ext ν
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro h0
  have hs := ν.parts_sum
  rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hs
  omega

private lemma filter_parts_card_gt_eq_empty {m d : ℕ} (h : m < d) :
    Finset.univ.filter (fun ν : m.Partition ↦ ν.parts.card = d) = ∅ := by
  ext ν
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro hd
  have hle : ν.parts.card ≤ m := by
    simpa [ν.parts_sum] using
      ν.parts.card_nsmul_le_sum (a := 1) fun _ hx ↦ ν.parts_pos hx
  omega

private lemma taylorCoeff_u_Hscr_eq_sum_Icc {r : ℕ} (hr : 2 ≤ r) (y : ℂ) :
    iteratedDeriv (r - 1) (fun u ↦ Hscr u y) 0 / ((r - 1).factorial : ℂ) =
      ∑ d ∈ Finset.Icc 1 (r - 1),
        (((∑ ν ∈ Finset.univ.filter (fun ν : (r - 1).Partition ↦ ν.parts.card = d),
          C_nu ν : ℝ) : ℂ)) * y ^ d := by
  rw [taylorCoeff_u_Hscr_eq_sum (r - 1) y]
  have hrange : Finset.range (r - 1 + 1) = insert 0 (Finset.Icc 1 (r - 1)) := by
    ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), filter_parts_card_zero_eq_empty (by omega)]
  simp

/-- For all $r \ge 1$ and $d \le r - 1$, $C_{r,d}$ equals the sum of $C_\nu$ over partitions
$\nu \vdash r - 1$ of length $d$. -/
theorem C_rd_eq_sum_C_nu_of_le {r d : ℕ} (hr : 1 ≤ r) (hdr : d ≤ r - 1) :
    C_rd r d =
      ∑ ν ∈ Finset.univ.filter (fun ν : (r - 1).Partition ↦ ν.parts.card = d), C_nu ν := by
  rw [C_rd_def]
  have hfun : (fun y ↦ iteratedDeriv (r - 1) (fun u ↦ Hscr u y) 0 / ((r - 1).factorial : ℂ)) =
      fun y ↦ ∑ j ∈ Finset.range r,
        (((∑ ν ∈ Finset.univ.filter (fun ν : (r - 1).Partition ↦ ν.parts.card = j),
          C_nu ν : ℝ) : ℂ)) * y ^ j := by
    ext y
    rw [taylorCoeff_u_Hscr_eq_sum (r - 1) y, show r - 1 + 1 = r by omega]
  rw [hfun, iteratedDeriv_sum_pow_zero_div_factorial,
    ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot,
    Complex.ofReal_re]

/-- When $d > r - 1$, the array entry $C_{r,d}$ vanishes. -/
theorem C_rd_eq_zero_of_lt {r d : ℕ} (h : r - 1 < d) : C_rd r d = 0 := by
  rw [C_rd_def]
  have hfun : (fun y ↦ iteratedDeriv (r - 1) (fun u ↦ Hscr u y) 0 / ((r - 1).factorial : ℂ)) =
      fun y ↦ ∑ j ∈ Finset.range (r - 1 + 1),
        (((∑ ν ∈ Finset.univ.filter (fun ν : (r - 1).Partition ↦ ν.parts.card = j),
          C_nu ν : ℝ) : ℂ)) * y ^ j :=
    funext (taylorCoeff_u_Hscr_eq_sum (r - 1))
  rw [hfun, iteratedDeriv_sum_pow_zero_div_factorial,
    ite_eq_right_iff.mpr fun hmem ↦ by rw [Finset.mem_range] at hmem; omega, Complex.zero_re]

/-- For $r \ge 2$, the $d = 0$ entry $C_{r,0}$ vanishes. -/
theorem C_rd_zero_right {r : ℕ} (hr : 2 ≤ r) : C_rd r 0 = 0 := by
  rw [C_rd_eq_sum_C_nu_of_le (by omega) (Nat.zero_le _),
    filter_parts_card_zero_eq_empty (by omega), Finset.sum_empty]

/-- Unconditional partition formula for $C_{r,d}$ across all $(r, d) \in \mathbb{N}^2$. -/
theorem C_rd_eq_sum_C_nu_all (r d : ℕ) :
    C_rd r d =
      ∑ ν ∈ Finset.univ.filter (fun ν : (r - 1).Partition ↦ ν.parts.card = d), C_nu ν := by
  by_cases hdr : d ≤ r - 1
  · rw [C_rd_def]
    have hfun : (fun y ↦ iteratedDeriv (r - 1) (fun u ↦ Hscr u y) 0 / ((r - 1).factorial : ℂ)) =
        fun y ↦ ∑ j ∈ Finset.range (r - 1 + 1),
          (((∑ ν ∈ Finset.univ.filter (fun ν : (r - 1).Partition ↦ ν.parts.card = j),
            C_nu ν : ℝ) : ℂ)) * y ^ j :=
      funext (taylorCoeff_u_Hscr_eq_sum (r - 1))
    rw [hfun, iteratedDeriv_sum_pow_zero_div_factorial,
      ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot,
      Complex.ofReal_re]
  · rw [C_rd_eq_zero_of_lt (by omega), filter_parts_card_gt_eq_empty (by omega), Finset.sum_empty]

/-- Doubly graded partition decomposition: for $r \ge 2$ and $1 \le d \le r - 1$,
$C_{r,d} = \sum_{\nu \vdash r-1,\, \ell(\nu) = d} C_\nu$. -/
theorem C_rd_eq_sum_C_nu {r d : ℕ} (hr : 2 ≤ r) (hd1 : 1 ≤ d) (hdr : d ≤ r - 1) :
    C_rd r d =
      ∑ ν ∈ Finset.univ.filter (fun ν : (r - 1).Partition ↦ ν.parts.card = d), C_nu ν := by
  rw [C_rd_def]
  have hfun := funext (taylorCoeff_u_Hscr_eq_sum_Icc hr)
  rw [hfun, iteratedDeriv_sum_pow_zero_div_factorial,
    ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hd1, hdr⟩) hnot,
    Complex.ofReal_re]

/-- Nonnegativity of $C_{r,d}$ for all $r, d \in \mathbb{N}$. -/
theorem C_rd_nonneg (r d : ℕ) : 0 ≤ C_rd r d := by
  rw [C_rd_eq_sum_C_nu_all]
  exact Finset.sum_nonneg fun ν _ ↦ (C_nu_pos ν).le

/-- Strict positivity $C_{r,d} > 0$ throughout the triangular domain $r \ge 2$,
$1 \le d \le r - 1$. -/
theorem C_rd_pos {r d : ℕ} (hr : 2 ≤ r) (hd1 : 1 ≤ d) (hdr : d ≤ r - 1) :
    0 < C_rd r d := by
  rw [C_rd_eq_sum_C_nu hr hd1 hdr]
  let s : Multiset ℕ := (r - 1 - d + 1) ::ₘ Multiset.replicate (d - 1) 1
  have hs_sum : s.sum = r - 1 := by
    simp only [s, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega
  let ν₀ : (r - 1).Partition := Nat.Partition.ofSums (r - 1) s hs_sum
  have hν₀_parts : ν₀.parts = s := by
    dsimp only [ν₀]
    rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hrep
    · omega
    · rw [Multiset.mem_replicate] at hrep; omega
  have hmem : ν₀ ∈ Finset.univ.filter (fun ν : (r - 1).Partition ↦ ν.parts.card = d) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hν₀_parts]
    simp only [s, Multiset.card_cons, Multiset.card_replicate]
    omega
  exact lt_of_lt_of_le (C_nu_pos ν₀)
    (Finset.single_le_sum (fun ν _ ↦ (C_nu_pos ν).le) hmem)

/-- Row-sum identity: for $r \ge 2$, $C_r = \sum_{d=1}^{r-1} C_{r,d}$. -/
theorem C_const_eq_sum_C_rd {r : ℕ} (hr : 2 ≤ r) :
    C_const r = ∑ d ∈ Finset.Icc 1 (r - 1), C_rd r d := by
  rw [C_const_eq_sum_C_nu hr]
  have hmaps : ∀ ν ∈ (Finset.univ : Finset (r - 1).Partition),
      ν.parts.card ∈ Finset.Icc 1 (r - 1) := by
    intro ν _
    rw [Finset.mem_Icc]
    have hne0 : ν.parts.card ≠ 0 := fun h0 ↦ by
      have hs := ν.parts_sum
      rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hs
      omega
    have hle : ν.parts.card ≤ r - 1 := by
      simpa [ν.parts_sum] using
        ν.parts.card_nsmul_le_sum (a := 1) fun _ hx ↦ ν.parts_pos hx
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps C_nu]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd
  exact (C_rd_eq_sum_C_nu hr hd.1 hd.2).symm

/-- First-column hook identity: for every $r \ge 2$, $C_{r,1} = \rho_r$. -/
theorem C_rd_one_eq_rho_hook {r : ℕ} (hr : 2 ≤ r) : C_rd r 1 = rho_hook r := by
  rw [C_rd_eq_sum_C_nu hr le_rfl (by omega)]
  have hfilt :
      Finset.univ.filter (fun ν : (r - 1).Partition ↦ ν.parts.card = 1) =
        {Nat.Partition.indiscrete (r - 1)} := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h1 ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
      have hsum := ν.parts_sum
      rw [ha, Multiset.sum_singleton] at hsum
      subst hsum
      exact Nat.Partition.ext (ha.trans (Nat.Partition.indiscrete_parts (by omega)).symm)
    · rw [h, Nat.Partition.indiscrete_parts (by omega), Multiset.card_singleton]
  rw [hfilt, Finset.sum_singleton, C_nu_indiscrete hr]

private lemma sorted_pos_sum_four {l : List ℕ} (hsum : l.sum = 4) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hpw : l.Pairwise (· ≥ ·)) :
    l ∈ ([[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]] : List (List ℕ)) := by
  have hlen : l.length ≤ 4 := hsum ▸ List.length_le_sum_of_one_le l hpos
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · simp at hsum
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; simp
  · have ha := hpos a (by simp); have hb := hpos b (by simp)
    have hab : b ≤ a := (List.pairwise_cons.mp hpw).1 b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    rcases (by omega : (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · have ha := hpos a (by simp); have hb := hpos b (by simp); have hc := hpos c (by simp)
    have hab : b ≤ a := (List.pairwise_cons.mp hpw).1 b (by simp)
    have hac : c ≤ a := (List.pairwise_cons.mp hpw).1 c (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    (obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ b = 1 ∧ c = 1 := by omega); simp
  · have ha := hpos a (by simp); have hb := hpos b (by simp)
    have hc := hpos c (by simp); have hd := hpos d (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    (obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega); simp
  · simp only [List.length_cons] at hlen; omega

private lemma partition_four_card_iff (ν : (4 : ℕ).Partition) :
    (ν.parts.card = 2 ↔ ν = TauCeti.Nat.Partition.singletonSecondRow 2 ∨ ν = partTwoTwo) ∧
      (ν.parts.card = 3 ↔ ν = partTwoOneOne) ∧
      (ν.parts.card = 4 ↔ ν = TauCeti.Nat.Partition.ones 4) := by
  have hsort_ones : (TauCeti.Nat.Partition.ones 4).parts.sort (· ≥ ·) = [1, 1, 1, 1] := by
    rw [TauCeti.Nat.Partition.ones_parts]
    have hrep : ∀ m : ℕ, (Multiset.replicate m 1).sort (· ≥ ·) = List.replicate m 1 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Multiset.replicate_succ, Multiset.sort_cons _ _ _ fun b hb ↦ by
          rw [Multiset.mem_replicate] at hb; omega, ih, List.replicate_succ]
    exact hrep 4
  have hsort_31 : (TauCeti.Nat.Partition.singletonSecondRow 2).parts.sort (· ≥ ·) = [3, 1] :=
    TauCeti.Nat.Partition.sort_parts_singletonSecondRow 2
  have hsort_22 : partTwoTwo.parts.sort (· ≥ ·) = [2, 2] := by
    rw [partTwoTwo_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
      Multiset.sort_singleton]
  have hsort_211 : partTwoOneOne.parts.sort (· ≥ ·) = [2, 1, 1] := by
    rw [partTwoOneOne_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
      Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]
  have heq_iff : ∀ p : (4 : ℕ).Partition,
      ν = p ↔ ν.parts.sort (· ≥ ·) = p.parts.sort (· ≥ ·) :=
    fun p ↦ ⟨fun h ↦ h ▸ rfl, fun h ↦ Nat.Partition.sort_parts_injective h⟩
  rw [← Multiset.length_sort (s := ν.parts) (· ≥ ·), heq_iff, heq_iff, heq_iff, heq_iff,
    hsort_31, hsort_22, hsort_211, hsort_ones]
  have hmem := sorted_pos_sum_four (Nat.Partition.sum_sort_parts ν)
    (fun x hx ↦ ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx))
    (Multiset.pairwise_sort ν.parts (· ≥ ·))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h <;> rw [h] <;> decide

/-- Concrete $r = 5$, $d = 1$ entry: $C_{5,1} = C_{(4)}$. -/
theorem C_rd_five_one : C_rd 5 1 = C_nu (Nat.Partition.indiscrete 4) := by
  rw [C_rd_one_eq_rho_hook (by omega), ← C_nu_indiscrete (r := 5) (by omega)]

/-- Concrete $r = 5$, $d = 2$ entry: $C_{5,2} = C_{(3,1)} + C_{(2,2)}$. -/
theorem C_rd_five_two :
    C_rd 5 2 = C_nu (TauCeti.Nat.Partition.singletonSecondRow 2) + C_nu partTwoTwo := by
  rw [C_rd_eq_sum_C_nu (by omega) (by omega) (by omega), show (5 - 1 : ℕ) = 4 by rfl]
  have hfilt :
      Finset.univ.filter (fun ν : (4 : ℕ).Partition ↦ ν.parts.card = 2) =
        {TauCeti.Nat.Partition.singletonSecondRow 2, partTwoTwo} := by
    ext ν
    simp [(partition_four_card_iff ν).1]
  have hne : TauCeti.Nat.Partition.singletonSecondRow 2 ≠ partTwoTwo := by
    intro h
    have hc := congrArg (fun p : (4 : ℕ).Partition ↦ p.parts.count 2) h
    simp [TauCeti.Nat.Partition.singletonSecondRow_parts, partTwoTwo_parts] at hc
  rw [hfilt, Finset.sum_pair hne]

/-- Concrete $r = 5$, $d = 3$ entry: $C_{5,3} = C_{(2,1,1)}$. -/
theorem C_rd_five_three : C_rd 5 3 = C_nu partTwoOneOne := by
  rw [C_rd_eq_sum_C_nu (by omega) (by omega) (by omega), show (5 - 1 : ℕ) = 4 by rfl]
  have hfilt :
      Finset.univ.filter (fun ν : (4 : ℕ).Partition ↦ ν.parts.card = 3) = {partTwoOneOne} := by
    ext ν
    simp [(partition_four_card_iff ν).2.1]
  rw [hfilt, Finset.sum_singleton]

/-- Concrete $r = 5$, $d = 4$ entry: $C_{5,4} = C_{(1,1,1,1)}$. -/
theorem C_rd_five_four : C_rd 5 4 = C_nu (TauCeti.Nat.Partition.ones 4) := by
  rw [C_rd_eq_sum_C_nu (by omega) (by omega) (by omega), show (5 - 1 : ℕ) = 4 by rfl]
  have hfilt :
      Finset.univ.filter (fun ν : (4 : ℕ).Partition ↦ ν.parts.card = 4) =
        {TauCeti.Nat.Partition.ones 4} := by
    ext ν
    simp [(partition_four_card_iff ν).2.2]
  rw [hfilt, Finset.sum_singleton]

/-- Concrete $r = 5$ row decomposition: $C_5 = C_{5,1} + C_{5,2} + C_{5,3} + C_{5,4}$. -/
theorem C_const_five_eq_sum_C_rd :
    C_const 5 = C_rd 5 1 + C_rd 5 2 + C_rd 5 3 + C_rd 5 4 := by
  rw [C_const_eq_sum_C_rd (by omega),
    show Finset.Icc 1 (5 - 1) = insert 1 (insert 2 {3, 4}) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  ring

end DoublyGradedTriangle

section ColumnSums

/-- Series expansion $b_q = \sum_{k \ge 1} a_k(q)$ for every $q \ge 1$. -/
theorem b_seq_eq_tsum_a_coeff {q : ℕ} (hq : 1 ≤ q) :
    b_seq q = ∑' k : ℕ, a_coeff (k + 1) q := by
  apply Complex.ofReal_injective
  rw [← B_fun_one_eq_b_seq hq, B_fun_def, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ by simp

/-- Strict positivity $b_q > 0$ for every $q \ge 1$. -/
theorem b_seq_pos {q : ℕ} (hq : 1 ≤ q) : 0 < b_seq q := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  rw [b_seq_eq_tsum_a_coeff hq]
  have hsum : Summable fun k : ℕ ↦ a_coeff (k + 1) (m + 1) :=
    (summable_a_coeff_pow zero_le_one m).congr fun k ↦ by
      rw [abs_of_pos (a_coeff_pos (by omega)), one_pow, mul_one]
  exact lt_of_lt_of_le (a_coeff_pos hq)
    (hsum.le_tsum 0 fun k _ ↦ (a_coeff_pos hq).le)

/-- Summability of the positive sequence $(b_q)_{q \ge 1}$. -/
theorem summable_b_seq : Summable fun q : ℕ ↦ b_seq (q + 1) := by
  refine (summable_inv_add_one_sq.mul_left (Real.exp 1)).of_nonneg_of_le
    (fun _ ↦ (b_seq_pos (by omega)).le) fun q ↦ ?_
  rw [b_seq_eq_tsum_a_coeff (by omega)]
  have h := tsum_a_coeff_pow_le zero_le_one q
  refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) h
  rw [abs_of_pos (a_coeff_pos (by omega)), one_pow, mul_one]

private lemma summable_strictMono_b_seq (d : ℕ) :
    Summable fun q : {q : Fin d → ℕ // StrictMono q} ↦ ∏ j : Fin d, b_seq (q.1 j + 1) := by
  have hc : ∀ _ : Fin d, Summable fun n : ℕ ↦ ‖(b_seq (n + 1) : ℂ)‖ := fun _ ↦
    summable_b_seq.congr fun n ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (b_seq_pos (by omega)).le]
  have hall : Summable fun q : Fin d → ℕ ↦ ∏ j : Fin d, b_seq (q j + 1) :=
    (summable_norm_finProd hc).congr fun q ↦ by
      rw [← Complex.ofReal_prod, Complex.norm_real,
        Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (b_seq_pos (by omega)).le)]
  exact hall.comp_injective Subtype.val_injective

private lemma summable_and_tsum_comm_of_nonneg {α β : Type*} {f : α → β → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (hrow : ∀ a, Summable (f a))
    (htot : Summable fun a ↦ ∑' b, f a b) :
    (∀ b, Summable fun a ↦ f a b) ∧ (Summable fun b ↦ ∑' a, f a b) ∧
      (∑' a, ∑' b, f a b) = ∑' b, ∑' a, f a b := by
  have hprod : Summable fun p : α × β ↦ f p.1 p.2 :=
    (summable_prod_of_nonneg fun p ↦ hf p.1 p.2).mpr ⟨hrow, htot⟩
  have hprod' : Summable fun p : β × α ↦ f p.2 p.1 :=
    (Equiv.prodComm β α).summable_iff.mpr hprod
  obtain ⟨hcol, hcol_tot⟩ := (summable_prod_of_nonneg fun p ↦ hf p.2 p.1).mp hprod'
  refine ⟨hcol, hcol_tot, ?_⟩
  have hswap : (∑' p : α × β, f p.1 p.2) = ∑' p : β × α, f p.2 p.1 := by
    rw [← (Equiv.prodComm β α).tsum_eq (fun p : α × β ↦ f p.1 p.2)]
    rfl
  rw [← hprod.tsum_prod, hswap, hprod'.tsum_prod]

private lemma prod_tsum_eq_tsum_pi {d : ℕ} (g : Fin d → ℕ → ℝ)
    (hg_nn : ∀ j k, 0 ≤ g j k) (hg_sum : ∀ j, Summable (g j)) :
    (Summable fun κ : Fin d → ℕ ↦ ∏ j : Fin d, g j (κ j)) ∧
      (∏ j : Fin d, ∑' k : ℕ, g j k) = ∑' κ : Fin d → ℕ, ∏ j : Fin d, g j (κ j) := by
  induction d with
  | zero =>
    have _ : Unique (Fin 0 → ℕ) := ⟨⟨Fin.elim0⟩, fun x ↦ funext fun i ↦ i.elim0⟩
    refine ⟨hasSum_fintype _ |>.summable, ?_⟩
    rw [tsum_fintype, @Finset.univ_unique (Fin 0 → ℕ), Finset.sum_singleton]
    simp
  | succ d ih =>
    obtain ⟨hB_sum, hB_eq⟩ := ih (fun j ↦ g j.succ) (fun j ↦ hg_nn j.succ)
      (fun j ↦ hg_sum j.succ)
    have hB_nn : ∀ κ : Fin d → ℕ, 0 ≤ ∏ j : Fin d, g j.succ (κ j) :=
      fun _ ↦ Finset.prod_nonneg fun j _ ↦ hg_nn j.succ _
    have hP_sum : Summable fun p : ℕ × (Fin d → ℕ) ↦
        g 0 p.1 * ∏ j : Fin d, g j.succ (p.2 j) := by
      refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (hg_nn 0 p.1) (hB_nn p.2)).mpr
        ⟨fun k ↦ hB_sum.mul_left (g 0 k), ?_⟩
      simp_rw [tsum_mul_left]
      exact (hg_sum 0).mul_right _
    let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun κ ↦ (κ 0, fun j ↦ κ j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun κ ↦ by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
    have hsum_succ : Summable fun κ : Fin (d + 1) → ℕ ↦ ∏ j : Fin (d + 1), g j (κ j) :=
      (e.summable_iff.mpr hP_sum).congr fun κ ↦
        by simpa [e] using (Fin.prod_univ_succ (fun j ↦ g j (κ j))).symm
    refine ⟨hsum_succ, ?_⟩
    rw [Fin.prod_univ_succ, hB_eq]
    have htsum_P : (∑' p : ℕ × (Fin d → ℕ), g 0 p.1 * ∏ j : Fin d, g j.succ (p.2 j)) =
        (∑' k : ℕ, g 0 k) * ∑' κ : Fin d → ℕ, ∏ j : Fin d, g j.succ (κ j) := by
      rw [hP_sum.tsum_prod]
      simp_rw [tsum_mul_left, tsum_mul_right]
    rw [← htsum_P, ← e.tsum_eq]
    exact tsum_congr fun κ ↦ (Fin.prod_univ_succ (fun j ↦ g j (κ j))).symm

private def equivPiToSigmaPosTuple (d : ℕ) :
    (Fin d → ℕ) ≃ Σ r : ℕ, {k : Fin d → ℕ // k ∈ posTupleFinset (r + d) d} where
  toFun κ :=
    ⟨∑ j : Fin d, κ j, ⟨fun j ↦ κ j + 1, (mem_posTupleFinset _ d _).mpr
      ⟨fun j ↦ Nat.le_add_left 1 (κ j), by simp [Finset.sum_add_distrib]⟩⟩⟩
  invFun p := fun j ↦ p.2.1 j - 1
  left_inv κ := funext fun _ ↦ rfl
  right_inv p := by
    rcases p with ⟨r, ⟨k, hk⟩⟩
    obtain ⟨hk1, hksum⟩ := (mem_posTupleFinset (r + d) d k).mp hk
    have hsum_sub : (∑ j : Fin d, (k j - 1)) = r := by
      have hadd : (∑ j : Fin d, (k j - 1)) + d = ∑ j : Fin d, k j := by
        have h1 : ∑ j : Fin d, ((k j - 1) + 1) = ∑ j : Fin d, k j :=
          Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hk1 j)
        simpa [Finset.sum_add_distrib] using h1
      omega
    subst hsum_sub
    exact congrArg (Sigma.mk _) (Subtype.ext (funext fun j ↦ Nat.sub_add_cancel (hk1 j)))

private lemma taylorCoeff_Hscr_one_eq_tsum (d : ℕ) :
    iteratedDeriv d (Hscr 1) 0 / (d.factorial : ℂ) =
      (((∑' q : {q : Fin d → ℕ // StrictMono q}, ∏ j : Fin d, b_seq (q.1 j + 1) : ℝ) : ℂ)) := by
  let c : ℕ → ℕ → ℂ := fun q k ↦ if k = 1 then (b_seq (q + 1) : ℂ) else 0
  have hH1 : Hscr 1 = fun y : ℂ ↦ ∏' q : ℕ, (1 + ∑' k : ℕ, c q (k + 1) * y ^ (k + 1)) := by
    ext y
    rw [Hscr_eval_one_left]
    refine tprod_congr fun q ↦ ?_
    congr 1
    rw [tsum_eq_single 0 fun k hk ↦ by simp [c, hk]]
    simp [c, mul_comm]
  have hc_sum : ∀ q : ℕ, Summable fun k : ℕ ↦ ‖c q (k + 1)‖ * (1 : ℝ) ^ (k + 1) := fun q ↦
    (hasSum_single 0 fun k hk ↦ by simp [c, hk]).summable
  have hc_le : ∀ q : ℕ,
      ∑' k : ℕ, ‖c q (k + 1)‖ * (1 : ℝ) ^ (k + 1) ≤ b_seq (q + 1) := fun q ↦ by
    rw [tsum_eq_single 0 fun k hk ↦ by simp [c, hk]]
    have hb0 : 0 ≤ b_seq (q + 1) := (b_seq_pos (by omega)).le
    simp [c, abs_of_nonneg hb0]
  rw [hH1, iteratedDeriv_tprod_one_add_tsum_pow zero_lt_one summable_b_seq hc_sum hc_le d]
  have hmem_d : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
  rw [Finset.sum_eq_single_of_mem d hmem_d fun j _ hjd ↦ by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨_, hksum⟩ := (mem_posTupleFinset d j k).mp hk
    have hnot_all : ¬ ∀ i : Fin j, k i = 1 := fun hall ↦ by
      have hj_eq : j = d := by simpa [hall] using hksum
      exact hjd hj_eq
    push Not at hnot_all
    rcases hnot_all with ⟨i₀, hi₀⟩
    convert tsum_zero with q
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [c, hi₀])]
  have hk1_mem : (fun _ : Fin d ↦ 1) ∈ posTupleFinset d d :=
    (mem_posTupleFinset d d _).mpr ⟨fun _ ↦ le_rfl, by simp⟩
  rw [Finset.sum_eq_single_of_mem (fun _ : Fin d ↦ 1) hk1_mem fun k _ hk_ne ↦ by
    have hnot_all : ¬ ∀ i : Fin d, k i = 1 := fun hall ↦ hk_ne (funext hall)
    push Not at hnot_all
    rcases hnot_all with ⟨i₀, hi₀⟩
    convert tsum_zero with q
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [c, hi₀])]
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun q ↦ ?_
  simp [c]

private lemma strictMono_b_seq_and_col_C_rd {d : ℕ} (hd : 1 ≤ d) :
    Summable (fun r : ℕ ↦ C_rd (r + d + 1) d) ∧
      (∑' r : ℕ, C_rd (r + d + 1) d) =
        ∑' q : {q : Fin d → ℕ // StrictMono q}, ∏ j : Fin d, b_seq (q.1 j + 1) := by
  let α := {q : Fin d → ℕ // StrictMono q}
  let f : α → (Fin d → ℕ) → ℝ :=
    fun q κ ↦ ∏ j : Fin d, a_coeff (κ j + 1) (q.1 j + 1)
  have hf_nn : ∀ q κ, 0 ≤ f q κ :=
    fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (a_coeff_pos (by omega)).le
  have hrow_all : ∀ q : α,
      Summable (f q) ∧ ∑' κ : Fin d → ℕ, f q κ = ∏ j : Fin d, b_seq (q.1 j + 1) := fun q ↦ by
    have hsum_j : ∀ j : Fin d, Summable fun k : ℕ ↦ a_coeff (k + 1) (q.1 j + 1) := fun j ↦
      (summable_a_coeff_pow zero_le_one (q.1 j)).congr fun k ↦ by
        rw [abs_of_pos (a_coeff_pos (by omega)), one_pow, mul_one]
    obtain ⟨hs, heq⟩ := prod_tsum_eq_tsum_pi (fun j k ↦ a_coeff (k + 1) (q.1 j + 1))
      (fun _ _ ↦ (a_coeff_pos (by omega)).le) hsum_j
    refine ⟨hs, heq.symm.trans (Finset.prod_congr rfl fun j _ ↦ ?_)⟩
    exact (b_seq_eq_tsum_a_coeff (by omega)).symm
  have htot : Summable fun q : α ↦ ∑' κ : Fin d → ℕ, f q κ :=
    (summable_strictMono_b_seq d).congr fun q ↦ (hrow_all q).2.symm
  obtain ⟨_, hcol_tot, hcomm⟩ :=
    summable_and_tsum_comm_of_nonneg hf_nn (fun q ↦ (hrow_all q).1) htot
  have hsigma : Summable fun p : Σ r : ℕ, {k : Fin d → ℕ // k ∈ posTupleFinset (r + d) d} ↦
      ∑' q : α, f q ((equivPiToSigmaPosTuple d).symm p) :=
    (equivPiToSigmaPosTuple d).symm.summable_iff.mpr hcol_tot
  obtain ⟨hsigma_fib, hsum_r⟩ := (summable_sigma_of_nonneg fun p ↦
    tsum_nonneg fun q ↦ hf_nn q _).mp hsigma
  have hfib_eq : ∀ r : ℕ,
      (∑' x : {k : Fin d → ℕ // k ∈ posTupleFinset (r + d) d},
        ∑' q : α, f q ((equivPiToSigmaPosTuple d).symm ⟨r, x⟩)) =
      C_rd (r + d + 1) d := fun r ↦ by
    rw [tsum_fintype]
    let g : (Fin d → ℕ) → ℝ := fun k ↦ ∑' q : α, ∏ j : Fin d, a_coeff (k j) (q.1 j + 1)
    have hcongr :
        ∑ x : {k : Fin d → ℕ // k ∈ posTupleFinset (r + d) d},
          (∑' q : α, f q ((equivPiToSigmaPosTuple d).symm ⟨r, x⟩)) =
        ∑ x : {k : Fin d → ℕ // k ∈ posTupleFinset (r + d) d}, g x.1 := by
      refine Finset.sum_congr rfl fun x _ ↦ tsum_congr fun q ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      have hk1 := ((mem_posTupleFinset (r + d) d x.1).mp x.2).1 j
      change a_coeff (x.1 j - 1 + 1) (q.1 j + 1) = a_coeff (x.1 j) (q.1 j + 1)
      rw [Nat.sub_add_cancel hk1]
    rw [hcongr, Finset.sum_coe_sort (posTupleFinset (r + d) d) g,
      sum_posTuple_a_coeff_eq_sum_C_nu (r + d) d]
    exact (C_rd_eq_sum_C_nu (r := r + d + 1) (by omega) hd (by omega)).symm
  refine ⟨hsum_r.congr hfib_eq, ?_⟩
  have hrhs_eq : (∑' q : α, ∏ j : Fin d, b_seq (q.1 j + 1)) =
      ∑' κ : Fin d → ℕ, ∑' q : α, f q κ :=
    (tsum_congr fun q ↦ (hrow_all q).2.symm).trans hcomm
  rw [hrhs_eq, ← (equivPiToSigmaPosTuple d).symm.tsum_eq (fun κ ↦ ∑' q : α, f q κ),
    hsigma.tsum_sigma' hsigma_fib]
  exact tsum_congr fun r ↦ (hfib_eq r).symm

/-- Every column $d \ge 1$ of the doubly graded array $(C_{r,d})_{r \ge d + 1}$ is summable. -/
theorem summable_C_rd_col {d : ℕ} (hd : 1 ≤ d) :
    Summable fun r : ℕ ↦ C_rd (r + d + 1) d :=
  (strictMono_b_seq_and_col_C_rd hd).1

/-- Elementary symmetric series representation of the $d$-th column mass ($d \ge 1$):
$S_d = \sum_{1 \le q_1 < \dots < q_d} b_{q_1} \cdots b_{q_d}$. -/
theorem S_col_eq_tsum_strictMono {d : ℕ} (hd : 1 ≤ d) :
    S_col d = ∑' q : {q : Fin d → ℕ // StrictMono q}, ∏ j : Fin d, b_seq (q.1 j + 1) :=
  (S_col_of_pos hd).trans (strictMono_b_seq_and_col_C_rd hd).2

/-- For every $d \ge 1$, the $d$-th column mass equals $[y^d] \mathscr{H}(1, y)$. -/
theorem S_col_eq_taylor_y {d : ℕ} (hd : 1 ≤ d) :
    (S_col d : ℂ) = iteratedDeriv d (Hscr 1) 0 / (d.factorial : ℂ) := by
  rw [S_col_eq_tsum_strictMono hd, taylorCoeff_Hscr_one_eq_tsum d]

/-- For all $d \in \mathbb{N}$ (including $d = 0$), $(S_d : \mathbb{C}) = [y^d] \mathscr{H}(1, y)$.
-/
theorem S_col_eq_taylor_y_all (d : ℕ) :
    (S_col d : ℂ) = iteratedDeriv d (Hscr 1) 0 / (d.factorial : ℂ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [S_col_zero, taylorCoeff_Hscr_one_eq_tsum 0]
    have _ : Unique {q : Fin 0 → ℕ // StrictMono q} :=
      { default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
        uniq := fun x ↦ Subtype.ext (funext fun i ↦ i.elim0) }
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    simp
  · exact S_col_eq_taylor_y hd

/-- Strict positivity $S_d > 0$ of every column mass $d \ge 0$. -/
theorem S_col_pos (d : ℕ) : 0 < S_col d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [S_col_zero]; exact zero_lt_one
  · rw [S_col_of_pos hd]
    have hpos : 0 < C_rd (0 + d + 1) d := C_rd_pos (by omega) hd (by omega)
    exact lt_of_lt_of_le hpos
      ((summable_C_rd_col hd).le_tsum 0 fun r _ ↦ C_rd_nonneg (r + d + 1) d)

/-- First column mass in terms of $(b_q)$: $S_1 = \sum_{q \ge 1} b_q$. -/
theorem S_col_one_eq : S_col 1 = ∑' q : ℕ, b_seq (q + 1) := by
  rw [S_col_eq_tsum_strictMono le_rfl]
  let e : ℕ ≃ {q : Fin 1 → ℕ // StrictMono q} :=
    { toFun := fun n ↦ ⟨fun _ : Fin 1 ↦ n, fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne⟩
      invFun := fun q ↦ q.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ Subtype.ext (funext fun i ↦ congrArg q.1 (Subsingleton.elim 0 i)) }
  rw [← e.tsum_eq]
  exact tsum_congr fun n ↦ Fin.prod_univ_one _

/-- First column mass as the sum of Segovia's hook constants: $S_1 = \sum_{r \ge 2} \rho_r$. -/
theorem S_col_one_eq_tsum_rho_hook : S_col 1 = ∑' r : ℕ, rho_hook (r + 2) := by
  rw [S_col_of_pos le_rfl]
  exact tsum_congr fun r ↦ C_rd_one_eq_rho_hook (by omega)

end ColumnSums

section TotalMassEulerMascheroni

private lemma one_add_b_seq_eq (q : ℕ) :
    1 + b_seq (q + 1) =
      (((q : ℝ) + 1) / ((q : ℝ) + 2)) * Real.exp (((q + 1 : ℕ) : ℝ)⁻¹) := by
  rw [b_seq_def]
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  have hq2 : (q : ℝ) + 2 ≠ 0 := by positivity
  have hden : (1 : ℝ) + 1 / ((q + 1 : ℕ) : ℝ) = ((q : ℝ) + 2) / ((q : ℝ) + 1) := by
    rw [show ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 by push_cast; rfl]
    field_simp [hq1]
    ring
  rw [add_sub_cancel, hden, one_div]
  field_simp [hq1, hq2]

private lemma prod_range_one_add_b_seq (n : ℕ) :
    ∏ q ∈ Finset.range n, (1 + b_seq (q + 1)) =
      Real.exp (harmonic n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, one_add_b_seq_eq n, harmonic_succ, Rat.cast_add,
      Rat.cast_inv, Rat.cast_natCast, Real.exp_add]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring]
    field_simp [hn1, hn2]

private lemma tendsto_prod_range_one_add_b_seq :
    Tendsto (fun n : ℕ ↦ ∏ q ∈ Finset.range n, (1 + b_seq (q + 1))) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  have heq : (fun n : ℕ ↦ ∏ q ∈ Finset.range n, (1 + b_seq (q + 1))) =
      fun n : ℕ ↦ Real.exp ((harmonic n : ℝ) - Real.log ((n : ℝ) + 1)) := by
    ext n
    rw [prod_range_one_add_b_seq n, Real.exp_sub, Real.exp_log (by positivity)]
  rw [heq]
  exact (Real.continuous_exp.tendsto Real.eulerMascheroniConstant).comp
    Real.tendsto_harmonic_sub_log_add_one

/-- Evaluation $\mathscr{H}(1, 1) = e^\gamma$ via the harmonic partial products
$\prod_{q=1}^n \frac{q}{q+1} e^{1/q} = e^{H_n}/(n+1) \to e^\gamma$. -/
theorem Hscr_one_one_eq_exp_eulerMascheroni :
    Hscr 1 1 = (Real.exp Real.eulerMascheroniConstant : ℂ) := by
  rw [Hscr_eval_one_left]
  have hsum_norm : Summable fun q : ℕ ↦ ‖(1 : ℂ) * (b_seq (q + 1) : ℂ)‖ :=
    summable_b_seq.congr fun q ↦ by
      rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (b_seq_pos (by omega)).le]
  have hm : Multipliable fun q : ℕ ↦ 1 + (1 : ℂ) * (b_seq (q + 1) : ℂ) :=
    multipliable_one_add_of_summable hsum_norm
  have htend1 := hm.hasProd.tendsto_prod_nat
  have htend2 : Tendsto (fun n : ℕ ↦ ∏ q ∈ Finset.range n, (1 + (1 : ℂ) * (b_seq (q + 1) : ℂ)))
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant : ℂ)) := by
    have hcast : (fun n : ℕ ↦ ∏ q ∈ Finset.range n, (1 + (1 : ℂ) * (b_seq (q + 1) : ℂ))) =
        fun n : ℕ ↦ (((∏ q ∈ Finset.range n, (1 + b_seq (q + 1)) : ℝ) : ℂ)) := by
      ext n; push_cast; simp
    rw [hcast]
    exact (Complex.continuous_ofReal.tendsto _).comp tendsto_prod_range_one_add_b_seq
  exact tendsto_nhds_unique htend1 htend2

private lemma summable_finset_prod_b_seq :
    Summable fun s : Finset ℕ ↦ ∏ q ∈ s, b_seq (q + 1) := by
  refine summable_of_sum_le (c := Real.exp (∑' q : ℕ, b_seq (q + 1)))
    (fun s ↦ Finset.prod_nonneg fun q _ ↦ (b_seq_pos (by omega)).le)
    fun u ↦ ?_
  let Q := (u.biUnion id).sup id + 1
  have hsub : u ⊆ (Finset.range Q).powerset := by
    intro s hs
    rw [Finset.mem_powerset]
    intro q hq
    have hmem : q ∈ u.biUnion id := Finset.mem_biUnion.mpr ⟨s, hs, hq⟩
    have hle : q ≤ (u.biUnion id).sup id := Finset.le_sup (f := id) hmem
    exact Finset.mem_range.mpr (by omega)
  calc
    ∑ s ∈ u, ∏ q ∈ s, b_seq (q + 1)
      ≤ ∑ s ∈ (Finset.range Q).powerset, ∏ q ∈ s, b_seq (q + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun s _ _ ↦ Finset.prod_nonneg fun q _ ↦ (b_seq_pos (by omega)).le
    _ = ∏ q ∈ Finset.range Q, (1 + b_seq (q + 1)) := (Finset.prod_one_add _).symm
    _ ≤ Real.exp (∑ q ∈ Finset.range Q, b_seq (q + 1)) :=
        Real.prod_one_add_le_exp_sum _ fun q ↦ (b_seq_pos (by omega)).le
    _ ≤ Real.exp (∑' q : ℕ, b_seq (q + 1)) :=
        Real.exp_le_exp.mpr (summable_b_seq.sum_le_tsum _ fun q _ ↦ (b_seq_pos (by omega)).le)

private lemma tsum_finset_prod_b_seq_eq :
    (∑' s : Finset ℕ, ∏ q ∈ s, b_seq (q + 1)) = Real.exp Real.eulerMascheroniConstant := by
  have hexh : ∀ s : Finset ℕ, ∀ᶠ Q in atTop, s ∈ (Finset.range Q).powerset := fun s ↦ by
    rw [eventually_atTop]
    refine ⟨s.sup id + 1, fun Q hQ ↦ Finset.mem_powerset.mpr fun q hq ↦ ?_⟩
    have hle : q ≤ s.sup id := Finset.le_sup (f := id) hq
    exact Finset.mem_range.mpr (by omega)
  have htend1 := tendsto_sum_of_exhausting_finset summable_finset_prod_b_seq hexh
  have htend2 : Tendsto (fun Q : ℕ ↦ ∑ s ∈ (Finset.range Q).powerset, ∏ q ∈ s, b_seq (q + 1))
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
    simpa only [Finset.prod_one_add] using tendsto_prod_range_one_add_b_seq
  exact tendsto_nhds_unique htend1 htend2

private def equivFinsetSigmaCard :
    Finset ℕ ≃ Σ d : ℕ, {s : Finset ℕ // s.card = d} where
  toFun s := ⟨s.card, ⟨s, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨d, ⟨s, rfl⟩⟩; rfl

private def strictMonoEquivFinsetCard (d : ℕ) :
    {q : Fin d → ℕ // StrictMono q} ≃ {s : Finset ℕ // s.card = d} where
  toFun q := ⟨Finset.image q.1 Finset.univ,
    (Finset.card_image_of_injective Finset.univ q.2.injective).trans (by simp)⟩
  invFun s := ⟨s.1.orderEmbOfFin s.2, (s.1.orderEmbOfFin s.2).strictMono⟩
  left_inv q := by
    ext i
    have hmem : ∀ x : Fin d, q.1 x ∈ Finset.image q.1 Finset.univ :=
      fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)
    exact congrFun (Finset.orderEmbOfFin_unique
      ((Finset.card_image_of_injective Finset.univ q.2.injective).trans (by simp))
      hmem q.2).symm i
  right_inv s := by ext x; simp [Finset.image_orderEmbOfFin_univ]

private lemma S_col_eq_tsum_finsetCard (d : ℕ) :
    S_col d = ∑' s : {s : Finset ℕ // s.card = d}, ∏ q ∈ s.1, b_seq (q + 1) := by
  rw [← (strictMonoEquivFinsetCard d).tsum_eq (fun s ↦ ∏ q ∈ s.1, b_seq (q + 1))]
  have hterm : ∀ q : {q : Fin d → ℕ // StrictMono q},
      (∏ x ∈ ((strictMonoEquivFinsetCard d) q).1, b_seq (x + 1)) =
        ∏ j : Fin d, b_seq (q.1 j + 1) := fun q ↦ by
    dsimp only [strictMonoEquivFinsetCard]
    exact Finset.prod_image fun i _ j _ hij ↦ q.2.injective hij
  simp_rw [hterm]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [S_col_zero]
    have _ : Unique {q : Fin 0 → ℕ // StrictMono q} :=
      { default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
        uniq := fun x ↦ Subtype.ext (funext fun i ↦ i.elim0) }
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    simp
  · exact S_col_eq_tsum_strictMono hd

/-- Summability of the sequence $(S_d)_{d \ge 0}$ of column masses. -/
theorem summable_S_col : Summable S_col := by
  have hsigma : Summable fun p : Σ d : ℕ, {s : Finset ℕ // s.card = d} ↦
      ∏ q ∈ p.2.1, b_seq (q + 1) :=
    equivFinsetSigmaCard.symm.summable_iff.mpr summable_finset_prod_b_seq
  obtain ⟨_, hsum_d⟩ := (summable_sigma_of_nonneg fun p ↦
    Finset.prod_nonneg fun q _ ↦ (b_seq_pos (by omega)).le).mp hsigma
  exact hsum_d.congr fun d ↦ (S_col_eq_tsum_finsetCard d).symm

/-- Total mass identity: $\sum_{d \ge 0} S_d = e^\gamma$. -/
theorem tsum_S_col_eq_exp_eulerMascheroni :
    ∑' d : ℕ, S_col d = Real.exp Real.eulerMascheroniConstant := by
  rw [← tsum_finset_prod_b_seq_eq,
    ← equivFinsetSigmaCard.symm.tsum_eq (fun s : Finset ℕ ↦ ∏ q ∈ s, b_seq (q + 1))]
  simp_rw [show ∀ c, equivFinsetSigmaCard.symm c = c.2.1 from fun _ ↦ rfl]
  have hsigma : Summable fun p : Σ d : ℕ, {s : Finset ℕ // s.card = d} ↦
      ∏ q ∈ p.2.1, b_seq (q + 1) :=
    equivFinsetSigmaCard.symm.summable_iff.mpr summable_finset_prod_b_seq
  obtain ⟨hfib, _⟩ := (summable_sigma_of_nonneg fun p ↦
    Finset.prod_nonneg fun q _ ↦ (b_seq_pos (by omega)).le).mp hsigma
  rw [hsigma.tsum_sigma' hfib]
  exact tsum_congr fun d ↦ S_col_eq_tsum_finsetCard d

/-- Column-by-column doubly graded decomposition of $e^\gamma$:
$e^\gamma = 1 + \sum_{d \ge 1} \sum_{r \ge d+1} C_{r,d}$. -/
theorem exp_eulerMascheroni_eq_array_col :
    Real.exp Real.eulerMascheroniConstant =
      1 + ∑' d : ℕ, ∑' r : ℕ, C_rd (r + d + 2) (d + 1) := by
  rw [← tsum_S_col_eq_exp_eulerMascheroni, summable_S_col.tsum_eq_zero_add, S_col_zero]
  congr 1; refine tsum_congr fun d ↦ ?_
  rw [S_col_of_pos (by omega)]
  exact tsum_congr fun r ↦ by rw [show r + (d + 1) + 1 = r + d + 2 by omega]

private lemma row_tsum_C_rd_eq (r : ℕ) :
    (∑' d : ℕ, C_rd (r + 2) (d + 1)) = ∑ d ∈ Finset.Icc 1 (r + 1), C_rd (r + 2) d := by
  rw [tsum_eq_sum (s := Finset.range (r + 1)) fun d hd ↦ by
    rw [Finset.mem_range, not_lt] at hd; exact C_rd_eq_zero_of_lt (by omega)]
  rw [← Finset.Ico_succ_right_eq_Icc 1 (r + 1), Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Nat.add_comm 1 d]

private lemma col_tsum_rect_C_rd (d : ℕ) :
    Summable (fun R : ℕ ↦ C_rd (R + 2) (d + 1)) ∧
      (∑' R : ℕ, C_rd (R + 2) (d + 1)) = S_col (d + 1) := by
  have hsum_tail : Summable fun r : ℕ ↦ C_rd ((r + d) + 2) (d + 1) :=
    (summable_C_rd_col (d := d + 1) (by omega)).congr fun r ↦ by
      rw [show r + (d + 1) + 1 = (r + d) + 2 by omega]
  have hsum_R : Summable fun R : ℕ ↦ C_rd (R + 2) (d + 1) :=
    (summable_nat_add_iff d).mp hsum_tail
  refine ⟨hsum_R, ?_⟩
  have hsplit := hsum_R.sum_add_tsum_nat_add d
  have hzero : ∑ R ∈ Finset.range d, C_rd (R + 2) (d + 1) = 0 :=
    Finset.sum_eq_zero fun R hR ↦ C_rd_eq_zero_of_lt (by rw [Finset.mem_range] at hR; omega)
  rw [hzero, zero_add] at hsplit
  rw [← hsplit, S_col_of_pos (by omega)]
  exact tsum_congr fun r ↦ by rw [show (r + d) + 2 = r + (d + 1) + 1 by omega]

private lemma rect_C_rd_swap :
    Summable (fun r : ℕ ↦ ∑' d : ℕ, C_rd (r + 2) (d + 1)) ∧
      (∑' d : ℕ, S_col (d + 1)) = ∑' r : ℕ, ∑' d : ℕ, C_rd (r + 2) (d + 1) := by
  have htot : Summable fun d : ℕ ↦ ∑' R : ℕ, C_rd (R + 2) (d + 1) :=
    ((summable_nat_add_iff 1).mpr summable_S_col).congr fun d ↦ (col_tsum_rect_C_rd d).2.symm
  obtain ⟨_, hsum_R, hcomm⟩ := summable_and_tsum_comm_of_nonneg
    (f := fun d R : ℕ ↦ C_rd (R + 2) (d + 1)) (fun _ _ ↦ C_rd_nonneg _ _)
    (fun d ↦ (col_tsum_rect_C_rd d).1) htot
  exact ⟨hsum_R, (tsum_congr fun d ↦ (col_tsum_rect_C_rd d).2.symm).trans hcomm⟩

/-- Row-by-row doubly graded decomposition of $e^\gamma$:
$e^\gamma = 1 + \sum_{r \ge 2} \sum_{d=1}^{r-1} C_{r,d}$. -/
theorem exp_eulerMascheroni_eq_row_sum :
    Real.exp Real.eulerMascheroniConstant =
      1 + ∑' r : ℕ, ∑ d ∈ Finset.Icc 1 (r + 1), C_rd (r + 2) d := by
  rw [← tsum_S_col_eq_exp_eulerMascheroni, summable_S_col.tsum_eq_zero_add, S_col_zero,
    rect_C_rd_swap.2]
  exact congrArg (1 + ·) (tsum_congr row_tsum_C_rd_eq)

/-- Summability of the diagonal constants $(C_r)_{r \ge 2}$. -/
theorem summable_C_const : Summable fun r : ℕ ↦ C_const (r + 2) :=
  rect_C_rd_swap.1.congr fun r ↦
    (row_tsum_C_rd_eq r).trans (C_const_eq_sum_C_rd (r := r + 2) (by omega)).symm

/-- Fixed-excess diagonal decomposition of $e^\gamma$:
$e^\gamma = 1 + \sum_{r \ge 2} C_r$. -/
theorem exp_eulerMascheroni_eq_one_add_tsum_C_const :
    Real.exp Real.eulerMascheroniConstant = 1 + ∑' r : ℕ, C_const (r + 2) := by
  rw [exp_eulerMascheroni_eq_row_sum]
  exact congrArg (1 + ·) (tsum_congr fun r ↦ (C_const_eq_sum_C_rd (r := r + 2) (by omega)).symm)

end TotalMassEulerMascheroni

end Papers.arxiv_2608_22561
