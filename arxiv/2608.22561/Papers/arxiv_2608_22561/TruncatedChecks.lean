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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2608_22561.Defs
public import Papers.arxiv_2608_22561.PartConcentration
public import Papers.arxiv_2608_22561.PartitionDecomposition
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2608_22561.AnalyticTools
import Papers.arxiv_2608_22561.DiagonalAsymptotics
import Papers.arxiv_2608_22561.DiagonalGenerating
import Papers.arxiv_2608_22561.DoublyGradedColumns

/-!
# Truncated Generating-Product Checks and Multi-Route Consistency

Formalizes the finite-product and truncated-series verification identities of `arXiv:2608.22561v1`,
*Young-lattice diagonals and a doubly graded multiple-zeta decomposition of $e^\gamma$* by Ricardo
Gómez-Aíza, under standard Lean axioms:

## Main declarations

* Finite-$Q$, degree-$(R-1)$ truncated excess product $\mathcal{H}_{Q,R}(u)$ (`HcalTrunc`), exact
  coefficient invariance modulo $u^R$, uniform $O(q^{-2})$ omitted-factor bounds on compact disks,
  and convergence $[u^{r-1}]\mathcal{H}_{Q,R}(u) \to C_r = \sum_{\nu \vdash r-1} C_\nu$ as
  $Q \to \infty$, including the explicit five-partition $r = 5$ check.
* Truncated doubly graded product $\mathscr{H}_{Q,R}(u, y)$ (`HscrTrunc`), exact finite-order row
  sums and hook first-column identities at every truncation $(Q, R)$, convergence to $(C_{r,d})$,
  and the $u = 1$ truncated column product `colTrunc` matching finite elementary symmetric
  polynomials of $(b_q)$, column sums $S_d$, and total mass $e^\gamma$.
* Degree-$R$ truncated finite-$n$ diagonal product `diagTruncProd`, factor-by-factor and
  coefficient-level recursive updates for $D_r(n; z)$, and the synthesis of the three independent
  routes to $C_r$ together with the part-count concentration checks.

## Source correspondence

Corresponds to Section 8 (`\label{sec:computations}`, lines 2362–2513) of
`GomezYoungLattice.tex` (`arXiv:2608.22561v1`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set
open scoped Asymptotics BigOperators Nat Topology

namespace Papers.arxiv_2608_22561

section TruncatedProductHelpers
private lemma prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (Q : ℕ) (f : ℕ → M) :
    ∏ q ∈ Finset.Icc 1 Q, f q = ∏ q ∈ Finset.range Q, f (q + 1) := by
  rw [← Finset.Ico_succ_right_eq_Icc 1 Q, Order.succ_eq_add_one, Finset.prod_Ico_eq_prod_range]
  exact Finset.prod_congr rfl fun q _ ↦ by rw [Nat.add_comm 1 q]
private lemma Icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
private lemma prod_one_add_mul_eq_sum_powersetCard {S : Type*} [CommSemiring S]
    (t : Finset ℕ) (f : ℕ → S) (y : S) :
    ∏ q ∈ t, (1 + y * f q) =
      ∑ d ∈ Finset.range (t.card + 1), (∑ s ∈ t.powersetCard d, ∏ q ∈ s, f q) * y ^ d := by
  rw [Finset.prod_one_add]
  have hterm : ∀ s ∈ t.powerset, ∏ q ∈ s, (y * f q) = (∏ q ∈ s, f q) * y ^ s.card := fun s _ ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
  rw [Finset.sum_congr rfl hterm]
  have hmaps : ∀ s ∈ t.powerset, s.card ∈ Finset.range (t.card + 1) := fun s hs ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hs)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hpow : (t.powerset.filter fun s ↦ s.card = d) = t.powersetCard d := by
    ext s; rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]
  rw [hpow]
  have hconst : ∀ s ∈ t.powersetCard d, (∏ q ∈ s, f q) * y ^ s.card = (∏ q ∈ s, f q) * y ^ d :=
    fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ s, Differentiable ℂ (F i)) : Differentiable ℂ (fun u ↦ ∏ i ∈ s, F i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hstep : (fun u ↦ ∏ i ∈ insert a t, F i u) = fun u ↦ F a u * ∏ i ∈ t, F i u := by
      ext u; exact Finset.prod_insert ha
    rw [hstep]
    exact (hF a (Finset.mem_insert_self a t)).mul (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
private lemma taylorCoeff_finset_prod_congr_of_le {ι : Type*} (s : Finset ι) {F G : ι → ℂ → ℂ}
    (m : ℕ) (hF : ∀ i ∈ s, ContDiffAt ℂ (⊤ : WithTop ℕ∞) (F i) 0)
    (hG : ∀ i ∈ s, ContDiffAt ℂ (⊤ : WithTop ℕ∞) (G i) 0)
    (hcoeff : ∀ i ∈ s, ∀ k ≤ m,
      iteratedDeriv k (F i) 0 / (k.factorial : ℂ) = iteratedDeriv k (G i) 0 / (k.factorial : ℂ)) :
    iteratedDeriv m (fun u ↦ ∏ i ∈ s, F i u) 0 / (m.factorial : ℂ) =
      iteratedDeriv m (fun u ↦ ∏ i ∈ s, G i u) 0 / (m.factorial : ℂ) := by
  classical
  rw [iteratedDeriv_finset_prod_div_factorial s m hF,
    iteratedDeriv_finset_prod_div_factorial s m hG]
  refine Finset.sum_congr rfl fun e he ↦ Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_finsuppAntidiag] at he
  exact hcoeff i hi (e i) (he.1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
private lemma taylorCoeff_one_add_const_mul_succ {f : ℂ → ℂ} (hf : ContDiff ℂ (⊤ : WithTop ℕ∞) f)
    (w : ℂ) (k : ℕ) :
    iteratedDeriv (k + 1) (fun u ↦ 1 + w * f u) 0 / ((k + 1).factorial : ℂ) =
      w * (iteratedDeriv (k + 1) f 0 / ((k + 1).factorial : ℂ)) := by
  have hcd_f : ContDiffAt ℂ ((k + 1 : ℕ) : WithTop ℕ∞) f 0 := hf.contDiffAt.of_le le_top
  have hcd_m : ContDiffAt ℂ ((k + 1 : ℕ) : WithTop ℕ∞) (fun u ↦ w * f u) 0 :=
    (contDiffAt_const.mul hf.contDiffAt).of_le le_top
  have hadd : (fun u : ℂ ↦ (1 : ℂ) + w * f u) = (fun _ ↦ (1 : ℂ)) + fun u ↦ w * f u := rfl
  rw [hadd, iteratedDeriv_add (contDiffAt_const.of_le le_top) hcd_m, iteratedDeriv_const,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), zero_add,
    iteratedDeriv_const_mul w hcd_f, mul_div_assoc]
private lemma a_coeff_pos_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    |a_coeff (k + 1) q| * ρ ^ (k + 1) ≤
      (1 / (q : ℝ) ^ 2) * (ρ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
  rw [abs_of_pos (a_coeff_pos hq), a_coeff_def]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpow : (q : ℝ) ≤ (q : ℝ) ^ (k + 1) := le_self_pow₀ hq1 (by omega)
  have hq_succ : (q : ℝ) ≤ (q : ℝ) + 1 := by linarith
  have hfac : ((k + 1).factorial : ℝ) ≤ ((k + 1 + 1).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ (k + 1)))
  have hden : ((k + 1).factorial : ℝ) * (q : ℝ) ^ 2 ≤
      ((k + 1 + 1).factorial : ℝ) * (q : ℝ) ^ (k + 1) * ((q : ℝ) + 1) := by
    rw [sq, ← mul_assoc]; gcongr
  calc 1 / (((k + 1 + 1).factorial : ℝ) * (q : ℝ) ^ (k + 1) * ((q : ℝ) + 1)) * ρ ^ (k + 1)
      = ρ ^ (k + 1) / (((k + 1 + 1).factorial : ℝ) * (q : ℝ) ^ (k + 1) * ((q : ℝ) + 1)) := by ring
    _ ≤ ρ ^ (k + 1) / (((k + 1).factorial : ℝ) * (q : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (pow_nonneg hρ _) (by positivity) hden
    _ = (1 / (q : ℝ) ^ 2) * (ρ ^ (k + 1) / ((k + 1).factorial : ℝ)) := by ring
private lemma summable_a_coeff_pow_pos {ρ : ℝ} (hρ : 0 ≤ ρ) {q : ℕ} (hq : 1 ≤ q) :
    Summable fun k : ℕ ↦ |a_coeff (k + 1) q| * ρ ^ (k + 1) :=
  (((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial ρ)).mul_left
    (1 / (q : ℝ) ^ 2)).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hρ _)) (a_coeff_pos_bound hρ hq)
private lemma differentiable_B_fun_of_pos {q : ℕ} (hq : 1 ≤ q) : Differentiable ℂ (B_fun q) := by
  obtain ⟨j, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
  exact differentiable_B_fun_succ j
private lemma taylorCoeff_B_fun_of_pos {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    iteratedDeriv k (B_fun q) 0 / (k.factorial : ℂ) =
      if k = 0 then 0 else (a_coeff k q : ℂ) := by
  let c : ℕ → ℂ := fun j ↦ if j = 0 then 0 else (a_coeff j q : ℂ)
  have hc : Summable fun j : ℕ ↦ ‖c j‖ * (1 : ℝ) ^ j := by
    rw [← summable_nat_add_iff 1]
    exact (summable_a_coeff_pow_pos zero_le_one hq).congr fun j ↦ by simp [c, Complex.norm_real]
  have heq : B_fun q = fun u : ℂ ↦ ∑' j : ℕ, c j * u ^ j := by
    ext u; rw [B_fun_def]
    have hc_r : Summable fun j : ℕ ↦ ‖c j‖ * (‖u‖ + 1) ^ j := by
      rw [← summable_nat_add_iff 1]
      exact (summable_a_coeff_pow_pos (ρ := ‖u‖ + 1) (by positivity) hq).congr fun j ↦ by
        simp [c, Complex.norm_real]
    have hc_u : Summable fun j : ℕ ↦ c j * u ^ j := by
      refine (hc_r.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_).of_norm
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) (by linarith) j)
        (norm_nonneg _)
    rw [hc_u.tsum_eq_zero_add]; simp [c]
  rw [heq]; exact iteratedDeriv_tsum_pow_div_factorial zero_lt_one hc k
private lemma taylorCoeff_one_add_mul_trunc_eq {q R m : ℕ} (hq : 1 ≤ q) (hm : m < R)
    (y : ℂ) {k : ℕ} (hk : k ≤ m) :
    iteratedDeriv k
        (fun u : ℂ ↦ 1 + y * ∑ j ∈ Finset.Icc 1 (R - 1), (a_coeff j q : ℂ) * u ^ j) 0 /
      (k.factorial : ℂ) =
    iteratedDeriv k (fun u : ℂ ↦ 1 + y * B_fun q u) 0 / (k.factorial : ℂ) := by
  let c : ℕ → ℂ := fun j ↦ if j = 0 then 1 else y * (a_coeff j q : ℂ)
  have htrunc_eq : (fun u : ℂ ↦ 1 + y * ∑ j ∈ Finset.Icc 1 (R - 1), (a_coeff j q : ℂ) * u ^ j) =
      fun u : ℂ ↦ ∑ j ∈ insert 0 (Finset.Icc 1 (R - 1)), c j * u ^ j := by
    ext u; rw [Finset.sum_insert (by simp), Finset.mul_sum]
    simp only [c, ↓reduceIte, pow_zero, mul_one]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by rw [Finset.mem_Icc] at hj; omega
    simp [hj0, mul_assoc]
  rw [htrunc_eq, iteratedDeriv_sum_pow_zero_div_factorial]
  have hmem : k ∈ insert 0 (Finset.Icc 1 (R - 1)) := by
    rw [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot]
  cases k with
  | zero => simp [c, iteratedDeriv_zero, B_fun_zero]
  | succ k' =>
    rw [taylorCoeff_one_add_const_mul_succ (differentiable_B_fun_of_pos hq).contDiff y k',
      taylorCoeff_B_fun_of_pos hq (k' + 1)]; simp [c]
end TruncatedProductHelpers

section TruncatedExcessProduct
/-- The finite-$Q$, degree-$(R-1)$ truncated excess generating product
$\mathcal{H}_{Q,R}(u) = \prod_{q=1}^Q \bigl(1 + \sum_{k=1}^{R-1} a_k(q) u^k\bigr)$. -/
noncomputable def HcalTrunc (Q R : ℕ) (u : ℂ) : ℂ :=
  ∏ q ∈ Finset.Icc 1 Q, (1 + ∑ k ∈ Finset.Icc 1 (R - 1), (a_coeff k q : ℂ) * u ^ k)

/-- Unfolded definition of `HcalTrunc`. -/
theorem HcalTrunc_def (Q R : ℕ) (u : ℂ) : HcalTrunc Q R u =
    ∏ q ∈ Finset.Icc 1 Q, (1 + ∑ k ∈ Finset.Icc 1 (R - 1), (a_coeff k q : ℂ) * u ^ k) := by rfl

/-- At $Q = 0$, the empty product gives `HcalTrunc 0 R u = 1`. -/
@[simp] theorem HcalTrunc_zero_left (R : ℕ) (u : ℂ) : HcalTrunc 0 R u = 1 := by simp [HcalTrunc_def]

/-- At $u = 0$, `HcalTrunc Q R 0 = 1`. -/
@[simp] theorem HcalTrunc_zero_right (Q R : ℕ) : HcalTrunc Q R 0 = 1 := by
  rw [HcalTrunc_def]; refine Finset.prod_eq_one fun q _ ↦ ?_
  have hsum : ∑ k ∈ Finset.Icc 1 (R - 1), (a_coeff k q : ℂ) * (0 : ℂ) ^ k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [zero_pow (by rw [Finset.mem_Icc] at hk; omega), mul_zero]
  rw [hsum, add_zero]

/-- Factor-by-factor update of `HcalTrunc` from $Q$ to $Q + 1$. -/
theorem HcalTrunc_succ (Q R : ℕ) (u : ℂ) : HcalTrunc (Q + 1) R u =
    HcalTrunc Q R u * (1 + ∑ k ∈ Finset.Icc 1 (R - 1), (a_coeff k (Q + 1) : ℂ) * u ^ k) := by
  rw [HcalTrunc_def, HcalTrunc_def, Icc_one_succ Q,
    Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]

/-- For every $Q, R \in \mathbb{N}$, `HcalTrunc Q R` is entire on $\mathbb{C}$. -/
theorem differentiable_HcalTrunc (Q R : ℕ) : Differentiable ℂ (HcalTrunc Q R) := by
  rw [funext fun u ↦ HcalTrunc_def Q R u]
  exact differentiable_finset_prod _ fun _ _ ↦ (differentiable_const 1).add
    (Differentiable.fun_sum fun k _ ↦ (differentiable_id.pow k).const_mul _)

/-- Degree invariance modulo $u^R$: for every $m < R$, $[u^m]\mathcal{H}_{Q,R}(u)$ agrees with
$[u^m]\prod_{q=1}^Q (1 + \sum_{k \ge 1} a_k(q) u^k)$. -/
theorem taylorCoeff_HcalTrunc_eq_prod_one_add_tsum (Q : ℕ) {m R : ℕ} (hm : m < R) :
    iteratedDeriv m (HcalTrunc Q R) 0 / (m.factorial : ℂ) =
      iteratedDeriv m (fun u ↦ ∏ q ∈ Finset.Icc 1 Q,
        (1 + ∑' k : ℕ, (a_coeff (k + 1) q : ℂ) * u ^ (k + 1))) 0 / (m.factorial : ℂ) := by
  have h1 : HcalTrunc Q R = fun u ↦ ∏ q ∈ Finset.Icc 1 Q,
      (1 + (1 : ℂ) * ∑ k ∈ Finset.Icc 1 (R - 1), (a_coeff k q : ℂ) * u ^ k) := by
    ext u; simp [HcalTrunc_def]
  have h2 : (fun u : ℂ ↦ ∏ q ∈ Finset.Icc 1 Q,
      (1 + ∑' k : ℕ, (a_coeff (k + 1) q : ℂ) * u ^ (k + 1))) =
      fun u ↦ ∏ q ∈ Finset.Icc 1 Q, (1 + (1 : ℂ) * B_fun q u) := by ext u; simp [B_fun_def]
  rw [h1, h2]
  refine taylorCoeff_finset_prod_congr_of_le (Finset.Icc 1 Q) m
    (fun _ _ ↦ contDiffAt_const.add (contDiffAt_const.mul
      (ContDiffAt.sum fun k _ ↦ contDiffAt_const.mul (contDiff_id.pow k).contDiffAt)))
    (fun q hq ↦ contDiffAt_const.add (contDiffAt_const.mul
      (differentiable_B_fun_of_pos (Finset.mem_Icc.mp hq).1).contDiff.contDiffAt))
    (fun _ hq _ hk ↦ taylorCoeff_one_add_mul_trunc_eq (Finset.mem_Icc.mp hq).1 hm 1 hk)

/-- Equivalent degree invariance modulo $u^R$ in terms of the partial products of $\mathcal{H}$:
for $m < R$,
$[u^m]\mathcal{H}_{Q,R}(u) = [u^m]\prod_{q=0}^{Q-1} \frac{q+1}{q+2}(1 + \phi_{q+1}(u))$. -/
theorem taylorCoeff_HcalTrunc_eq_prod_range_phi (Q : ℕ) {m R : ℕ} (hm : m < R) :
    iteratedDeriv m (HcalTrunc Q R) 0 / (m.factorial : ℂ) =
      iteratedDeriv m (fun u ↦ ∏ q ∈ Finset.range Q,
        (((q : ℂ) + 1) / ((q : ℂ) + 2)) * (1 + phi (q + 1) u)) 0 / (m.factorial : ℂ) := by
  rw [taylorCoeff_HcalTrunc_eq_prod_one_add_tsum Q hm]
  congr 2; ext u; rw [prod_Icc_one_eq_prod_range]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have h := (hcalFactor_eq_one_add_tsum (q := q + 1) (by omega) u).symm
  rwa [show ((q + 1 : ℕ) : ℂ) = (q : ℂ) + 1 by push_cast; rfl,
    show (q : ℂ) + 1 + 1 = (q : ℂ) + 2 by ring] at h

/-- Quantitative uniform $O(q^{-2})$ bound on compact disks: for $\rho \ge 0$, $q \ge 1$, and
$u \in \overline{B}(0, \rho)$, the $q$-th factor of $\mathcal{H}(u)$ differs from $1$ by at most
$e^\rho / q^2$. -/
theorem norm_omittedFactor_sub_one_le {ρ : ℝ} (hρ : 0 ≤ ρ) {q : ℕ} (hq : 1 ≤ q) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) ρ) :
    ‖(1 + ∑' k : ℕ, (a_coeff (k + 1) q : ℂ) * u ^ (k + 1)) - 1‖ ≤
      Real.exp ρ / (q : ℝ) ^ 2 := by
  rw [add_sub_cancel_left]
  have hu_norm : ‖u‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hterm : ∀ k : ℕ, ‖(a_coeff (k + 1) q : ℂ) * u ^ (k + 1)‖ ≤
      |a_coeff (k + 1) q| * ρ ^ (k + 1) := fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu_norm _) (abs_nonneg _)
  have hsum_norm : Summable fun k : ℕ ↦ ‖(a_coeff (k + 1) q : ℂ) * u ^ (k + 1)‖ :=
    (summable_a_coeff_pow_pos hρ hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hexp0 := Real.summable_pow_div_factorial ρ
  have hexp1 : Summable fun k : ℕ ↦ ρ ^ (k + 1) / ((k + 1).factorial : ℝ) :=
    (summable_nat_add_iff 1).mpr hexp0
  have htsum_exp : ∑' k : ℕ, ρ ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp ρ := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; dsimp only; rw [hexp0.tsum_eq_zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; linarith
  calc ‖∑' k : ℕ, (a_coeff (k + 1) q : ℂ) * u ^ (k + 1)‖
      ≤ ∑' k : ℕ, ‖(a_coeff (k + 1) q : ℂ) * u ^ (k + 1)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, |a_coeff (k + 1) q| * ρ ^ (k + 1) :=
        hsum_norm.tsum_le_tsum hterm (summable_a_coeff_pow_pos hρ hq)
    _ ≤ ∑' k : ℕ, (1 / (q : ℝ) ^ 2) * (ρ ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
        (summable_a_coeff_pow_pos hρ hq).tsum_le_tsum (a_coeff_pos_bound hρ hq) (hexp1.mul_left _)
    _ = (1 / (q : ℝ) ^ 2) * ∑' k : ℕ, ρ ^ (k + 1) / ((k + 1).factorial : ℝ) := tsum_mul_left
    _ ≤ (1 / (q : ℝ) ^ 2) * Real.exp ρ := mul_le_mul_of_nonneg_left htsum_exp (by positivity)
    _ = Real.exp ρ / (q : ℝ) ^ 2 := by ring

/-- Equivalent uniform $O(q^{-2})$ bound for the $\phi_q$-form factor
$\frac{q}{q+1}(1 + \phi_q(u)) - 1$ on $\overline{B}(0, \rho)$. -/
theorem norm_hcalFactor_sub_one_le {ρ : ℝ} (hρ : 0 ≤ ρ) {q : ℕ} (hq : 1 ≤ q) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) ρ) :
    ‖((q : ℂ) / ((q : ℂ) + 1)) * (1 + phi q u) - 1‖ ≤ Real.exp ρ / (q : ℝ) ^ 2 := by
  rw [hcalFactor_eq_one_add_tsum hq u]; exact norm_omittedFactor_sub_one_le hρ hq hu

private lemma tendstoLocallyUniformlyOn_prod_range_B_fun :
    TendstoLocallyUniformlyOn
      (fun Q u ↦ ∏ q ∈ Finset.range Q, (1 + B_fun (q + 1) u)) Hcal atTop Set.univ := by
  have hinj := hasProdLocallyUniformlyOn_Hscr.tendstoLocallyUniformlyOn_finsetRange
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at hinj ⊢
  intro K _ hK
  have hunif := hinj (K ×ˢ ({(1 : ℂ)} : Set ℂ)) (Set.subset_univ _) (hK.prod isCompact_singleton)
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢; intro ε hε
  filter_upwards [hunif ε hε] with Q hQ u hu
  simpa only [one_mul, Hscr_eval_one_right] using hQ (u, (1 : ℂ)) ⟨hu, rfl⟩

/-- Complex Taylor-coefficient convergence: for $1 \le r \le R$, $[u^{r-1}]\mathcal{H}_{Q,R}(u)$
converges to $(C_r : \mathbb{C})$ as $Q \to \infty$. -/
theorem tendsto_HcalTrunc_taylorCoeff_complex {r R : ℕ} (hr : 1 ≤ r) (hR : r ≤ R) :
    Tendsto (fun Q : ℕ ↦ iteratedDeriv (r - 1) (HcalTrunc Q R) 0 / ((r - 1).factorial : ℂ))
      atTop (𝓝 (C_const r : ℂ)) := by
  have heq : (fun Q : ℕ ↦ iteratedDeriv (r - 1) (HcalTrunc Q R) 0 / ((r - 1).factorial : ℂ)) =
      fun Q : ℕ ↦ iteratedDeriv (r - 1) (fun u ↦ ∏ q ∈ Finset.range Q, (1 + B_fun (q + 1) u)) 0 /
        ((r - 1).factorial : ℂ) := by
    ext Q; rw [taylorCoeff_HcalTrunc_eq_prod_one_add_tsum Q (by omega)]
    congr 2; ext u; rw [prod_Icc_one_eq_prod_range]
    exact Finset.prod_congr rfl fun q _ ↦ by rw [B_fun_def]
  rw [heq, C_const_ofReal_eq_taylorCoeff r]
  refine tendsto_taylorCoeff_of_tendstoLocallyUniformlyOn isOpen_univ (Set.mem_univ 0)
    tendstoLocallyUniformlyOn_prod_range_B_fun (Eventually.of_forall fun Q ↦ ?_) (r - 1)
  exact (differentiable_finset_prod _ fun q _ ↦
    (differentiable_const 1).add (differentiable_B_fun_succ q)).differentiableOn

/-- Real Taylor-coefficient convergence: for $1 \le r \le R$ (in particular $2 \le r \le R$),
$\mathrm{Re}\,[u^{r-1}]\mathcal{H}_{Q,R}(u) \to C_r$ as $Q \to \infty$. -/
theorem tendsto_HcalTrunc_taylorCoeff_C_const {r R : ℕ} (hr : 1 ≤ r) (hR : r ≤ R) :
    Tendsto (fun Q : ℕ ↦ (iteratedDeriv (r - 1) (HcalTrunc Q R) 0 / ((r - 1).factorial : ℂ)).re)
      atTop (𝓝 (C_const r)) := by
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto (C_const r : ℂ)).comp
      (tendsto_HcalTrunc_taylorCoeff_complex hr hR)

end TruncatedExcessProduct

section PartitionRefinementAgreement
/-- Agreement of truncated product expansion with the partition refinement: for $2 \le r \le R$,
$\mathrm{Re}\,[u^{r-1}]\mathcal{H}_{Q,R}(u) \to \sum_{\nu \vdash r-1} C_\nu$ as $Q \to \infty$. -/
theorem tendsto_HcalTrunc_taylorCoeff_sum_C_nu {r R : ℕ} (hr : 2 ≤ r) (hR : r ≤ R) :
    Tendsto (fun Q : ℕ ↦ (iteratedDeriv (r - 1) (HcalTrunc Q R) 0 / ((r - 1).factorial : ℂ)).re)
      atTop (𝓝 (∑ ν : (r - 1).Partition, C_nu ν)) := by
  rw [← C_const_eq_sum_C_nu hr]; exact tendsto_HcalTrunc_taylorCoeff_C_const (by omega) hR

/-- Explicit five-partition decomposition check at $r = 5$:
$C_5 = C_{(4)} + C_{(3,1)} + C_{(2,2)} + C_{(2,1,1)} + C_{(1,1,1,1)}$. -/
theorem C_const_five_eq_sum_five_partitions : C_const 5 =
    C_nu (Nat.Partition.indiscrete 4) + C_nu (TauCeti.Nat.Partition.singletonSecondRow 2) +
      C_nu partTwoTwo + C_nu partTwoOneOne + C_nu (TauCeti.Nat.Partition.ones 4) := by
  rw [C_const_five_eq_sum_C_rd, C_rd_five_one, C_rd_five_two, C_rd_five_three, C_rd_five_four]; ring

/-- Exact closed-form evaluation of the five-partition sum at $r = 5$:
$C_{(4)} + C_{(3,1)} + C_{(2,2)} + C_{(2,1,1)} + C_{(1,1,1,1)} =
\frac{1}{5} - \frac{\pi^2}{80} - \frac{31\zeta(3)}{720} - \frac{7\pi^4}{86400}$. -/
theorem sum_five_partitions_eq_closed_form :
    C_nu (Nat.Partition.indiscrete 4) + C_nu (TauCeti.Nat.Partition.singletonSecondRow 2) +
        C_nu partTwoTwo + C_nu partTwoOneOne + C_nu (TauCeti.Nat.Partition.ones 4) =
      1 / 5 - Real.pi ^ 2 / 80 - 31 * (riemannZeta 3).re / 720 - 7 * Real.pi ^ 4 / 86400 := by
  rw [← C_const_five_eq_sum_five_partitions, C_const_five]

/-- Convergence of the truncated $[u^4]$ product coefficient ($5 \le R$) to the explicit
five-partition sum $C_{(4)} + C_{(3,1)} + C_{(2,2)} + C_{(2,1,1)} + C_{(1,1,1,1)}$. -/
theorem tendsto_HcalTrunc_four_sum_five_partitions {R : ℕ} (hR : 5 ≤ R) :
    Tendsto (fun Q : ℕ ↦ (iteratedDeriv 4 (HcalTrunc Q R) 0 / (Nat.factorial 4 : ℂ)).re) atTop
      (𝓝 (C_nu (Nat.Partition.indiscrete 4) + C_nu (TauCeti.Nat.Partition.singletonSecondRow 2) +
        C_nu partTwoTwo + C_nu partTwoOneOne + C_nu (TauCeti.Nat.Partition.ones 4))) := by
  rw [← C_const_five_eq_sum_five_partitions]
  simpa using tendsto_HcalTrunc_taylorCoeff_C_const (r := 5) (by omega) hR

/-- Convergence of the truncated $[u^4]$ product coefficient ($5 \le R$) to the closed-form value
$\frac{1}{5} - \frac{\pi^2}{80} - \frac{31\zeta(3)}{720} - \frac{7\pi^4}{86400}$. -/
theorem tendsto_HcalTrunc_four_closed_form {R : ℕ} (hR : 5 ≤ R) :
    Tendsto (fun Q : ℕ ↦ (iteratedDeriv 4 (HcalTrunc Q R) 0 / (Nat.factorial 4 : ℂ)).re) atTop
      (𝓝 (1 / 5 - Real.pi ^ 2 / 80 - 31 * (riemannZeta 3).re / 720 - 7 * Real.pi ^ 4 / 86400)) := by
  rw [← C_const_five]; simpa using tendsto_HcalTrunc_taylorCoeff_C_const (r := 5) (by omega) hR
end PartitionRefinementAgreement

section TruncatedDoublyGradedAndColumns
/-- The finite-$Q$, degree-$(R-1)$ truncated doubly graded generating product
$\mathscr{H}_{Q,R}(u, y) = \prod_{q=1}^Q \bigl(1 + y \sum_{k=1}^{R-1} a_k(q) u^k\bigr)$. -/
noncomputable def HscrTrunc (Q R : ℕ) (u y : ℂ) : ℂ :=
  ∏ q ∈ Finset.Icc 1 Q, (1 + y * ∑ k ∈ Finset.Icc 1 (R - 1), (a_coeff k q : ℂ) * u ^ k)

/-- Unfolded definition of `HscrTrunc`. -/
theorem HscrTrunc_def (Q R : ℕ) (u y : ℂ) : HscrTrunc Q R u y =
    ∏ q ∈ Finset.Icc 1 Q, (1 + y * ∑ k ∈ Finset.Icc 1 (R - 1), (a_coeff k q : ℂ) * u ^ k) := by rfl

/-- Specializing $y = 1$ in `HscrTrunc` recovers `HcalTrunc`. -/
@[simp] theorem HscrTrunc_eval_one_right (Q R : ℕ) (u : ℂ) :
    HscrTrunc Q R u 1 = HcalTrunc Q R u := by simp [HscrTrunc_def, HcalTrunc_def]

/-- Specializing $u = 0$ in `HscrTrunc` gives $1$. -/
@[simp] theorem HscrTrunc_zero_left (Q R : ℕ) (y : ℂ) : HscrTrunc Q R 0 y = 1 := by
  rw [HscrTrunc_def]; refine Finset.prod_eq_one fun q _ ↦ ?_
  have hsum : ∑ k ∈ Finset.Icc 1 (R - 1), (a_coeff k q : ℂ) * (0 : ℂ) ^ k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [zero_pow (by rw [Finset.mem_Icc] at hk; omega), mul_zero]
  rw [hsum, mul_zero, add_zero]

/-- Specializing $y = 0$ in `HscrTrunc` gives $1$. -/
@[simp] theorem HscrTrunc_zero_right (Q R : ℕ) (u : ℂ) : HscrTrunc Q R u 0 = 1 := by
  simp [HscrTrunc_def]

private noncomputable def cRdTrunc (Q r d : ℕ) : ℝ :=
  ∑ s ∈ (Finset.Icc 1 Q).powersetCard d,
    ∑ e ∈ (s.finsuppAntidiag (r - 1)).filter (fun e ↦ ∀ q ∈ s, 1 ≤ e q), ∏ q ∈ s, a_coeff (e q) q
private lemma taylorCoeff_u_HscrTrunc_eq_prod_B_fun (Q : ℕ) {m R : ℕ} (hm : m < R) (y : ℂ) :
    iteratedDeriv m (fun u ↦ HscrTrunc Q R u y) 0 / (m.factorial : ℂ) =
      iteratedDeriv m (fun u ↦ ∏ q ∈ Finset.Icc 1 Q, (1 + y * B_fun q u)) 0 /
        (m.factorial : ℂ) := by
  rw [show (fun u ↦ HscrTrunc Q R u y) = fun u ↦ ∏ q ∈ Finset.Icc 1 Q,
      (1 + y * ∑ k ∈ Finset.Icc 1 (R - 1), (a_coeff k q : ℂ) * u ^ k) from
      funext fun u ↦ HscrTrunc_def Q R u y]
  refine taylorCoeff_finset_prod_congr_of_le (Finset.Icc 1 Q) m
    (fun _ _ ↦ contDiffAt_const.add (contDiffAt_const.mul
      (ContDiffAt.sum fun k _ ↦ contDiffAt_const.mul (contDiff_id.pow k).contDiffAt)))
    (fun q hq ↦ contDiffAt_const.add (contDiffAt_const.mul
      (differentiable_B_fun_of_pos (Finset.mem_Icc.mp hq).1).contDiff.contDiffAt))
    (fun _ hq _ hk ↦ taylorCoeff_one_add_mul_trunc_eq (Finset.mem_Icc.mp hq).1 hm y hk)
private lemma taylorCoeff_prod_B_fun_subset {Q : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.Icc 1 Q) (m : ℕ) :
    iteratedDeriv m (fun u ↦ ∏ q ∈ s, B_fun q u) 0 / (m.factorial : ℂ) =
      ∑ e ∈ (s.finsuppAntidiag m).filter (fun e ↦ ∀ q ∈ s, 1 ≤ e q),
        ∏ q ∈ s, (a_coeff (e q) q : ℂ) := by
  have hcd : ∀ q ∈ s, ContDiffAt ℂ (⊤ : WithTop ℕ∞) (B_fun q) 0 :=
    fun q hq ↦ (differentiable_B_fun_of_pos (Finset.mem_Icc.mp (hs hq)).1).contDiff.contDiffAt
  rw [iteratedDeriv_finset_prod_div_factorial s m hcd, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs with hall
  · refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [taylorCoeff_B_fun_of_pos (Finset.mem_Icc.mp (hs hq)).1 (e q)]
    have hne : e q ≠ 0 := by have := hall q hq; omega
    simp [hne]
  · simp only [not_forall] at hall; rcases hall with ⟨q₀, hq₀, hlt⟩
    refine Finset.prod_eq_zero hq₀ ?_
    rw [taylorCoeff_B_fun_of_pos (Finset.mem_Icc.mp (hs hq₀)).1 (e q₀), show e q₀ = 0 by omega]
    simp
private lemma taylorCoeff_u_HscrTrunc_eq_poly (Q : ℕ) {r R : ℕ} (hr : 2 ≤ r) (hR : r ≤ R)
    (y : ℂ) :
    iteratedDeriv (r - 1) (fun u ↦ HscrTrunc Q R u y) 0 / ((r - 1).factorial : ℂ) =
      ∑ d ∈ Finset.Icc 1 (r - 1), (cRdTrunc Q r d : ℂ) * y ^ d := by
  rw [taylorCoeff_u_HscrTrunc_eq_prod_B_fun Q (by omega) y]
  let w : Finset ℕ → ℂ := fun s ↦
    ∑ e ∈ (s.finsuppAntidiag (r - 1)).filter (fun e ↦ ∀ q ∈ s, 1 ≤ e q),
      ∏ q ∈ s, (a_coeff (e q) q : ℂ)
  have hexp : (fun u : ℂ ↦ ∏ q ∈ Finset.Icc 1 Q, (1 + y * B_fun q u)) =
      ∑ s ∈ (Finset.Icc 1 Q).powerset, fun u : ℂ ↦ y ^ s.card * ∏ q ∈ s, B_fun q u := by
    ext u; rw [Finset.sum_apply, Finset.prod_one_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hprod_diff : ∀ s ⊆ Finset.Icc 1 Q, Differentiable ℂ (fun u ↦ ∏ q ∈ s, B_fun q u) :=
    fun s hs ↦ differentiable_finset_prod s fun q hq ↦
      differentiable_B_fun_of_pos (Finset.mem_Icc.mp (hs hq)).1
  have hcd_s : ∀ s ∈ (Finset.Icc 1 Q).powerset,
      ContDiffAt ℂ ((r - 1 : ℕ) : ℕ∞) (fun u : ℂ ↦ y ^ s.card * ∏ q ∈ s, B_fun q u) 0 :=
    fun s hs ↦ (contDiffAt_const.mul
      (hprod_diff s (Finset.mem_powerset.mp hs)).contDiff.contDiffAt).of_le le_top
  rw [hexp, iteratedDeriv_sum hcd_s, Finset.sum_div]
  have hterm : ∀ s ∈ (Finset.Icc 1 Q).powerset,
      iteratedDeriv (r - 1) (fun u : ℂ ↦ y ^ s.card * ∏ q ∈ s, B_fun q u) 0 /
        ((r - 1).factorial : ℂ) = w s * y ^ s.card := by
    intro s hs; have hs_sub := Finset.mem_powerset.mp hs
    have hcd_p : ContDiffAt ℂ ((r - 1 : ℕ) : WithTop ℕ∞) (fun u ↦ ∏ q ∈ s, B_fun q u) 0 :=
      (hprod_diff s hs_sub).contDiff.contDiffAt.of_le le_top
    rw [iteratedDeriv_const_mul (y ^ s.card) hcd_p, mul_div_assoc,
      taylorCoeff_prod_B_fun_subset hs_sub (r - 1), mul_comm]
  rw [Finset.sum_congr rfl hterm]
  have hvanish : ∀ s ∈ (Finset.Icc 1 Q).powerset, s.card ∉ Finset.Icc 1 (r - 1) →
      w s * y ^ s.card = 0 := by
    intro s _ hnot; rw [Finset.mem_Icc, not_and_or] at hnot
    suffices h0 : w s = 0 by rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at he
    rcases hnot with hc0 | hc_gt
    · have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hs0; have hsum := he.1.1; simp at hsum; omega
    · have hle : s.card ≤ s.sum e := by
        simpa using Finset.sum_le_sum (s := s) (f := fun _ ↦ (1 : ℕ)) (g := e) fun q hq ↦ he.2 q hq
      omega
  have hfilt : ∑ s ∈ (Finset.Icc 1 Q).powerset, w s * y ^ s.card =
      ∑ s ∈ (Finset.Icc 1 Q).powerset.filter (fun s ↦ s.card ∈ Finset.Icc 1 (r - 1)),
        w s * y ^ s.card := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    split_ifs with hmem
    · rfl
    · exact hvanish s hs hmem
  rw [hfilt]
  have hmaps : ∀ s ∈ (Finset.Icc 1 Q).powerset.filter (fun s ↦ s.card ∈ Finset.Icc 1 (r - 1)),
      s.card ∈ Finset.Icc 1 (r - 1) := fun _ hs ↦ (Finset.mem_filter.mp hs).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hpow_eq : ((Finset.Icc 1 Q).powerset.filter (fun s ↦ s.card ∈ Finset.Icc 1 (r - 1))).filter
        (fun s ↦ s.card = d) = (Finset.Icc 1 Q).powersetCard d := by
    ext s; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hd⟩, h.2⟩⟩
  rw [hpow_eq]
  have hconst : ∀ s ∈ (Finset.Icc 1 Q).powersetCard d, w s * y ^ s.card = w s * y ^ d :=
    fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
  congr 1; dsimp only [w, cRdTrunc]; push_cast; rfl
private lemma taylorCoeff_u_y_HscrTrunc_eq (Q : ℕ) {r d R : ℕ} (hr : 2 ≤ r) (hR : r ≤ R)
    (hd1 : 1 ≤ d) (hdr : d ≤ r - 1) :
    iteratedDeriv d (fun y ↦ iteratedDeriv (r - 1) (fun u ↦ HscrTrunc Q R u y) 0 /
        ((r - 1).factorial : ℂ)) 0 / (d.factorial : ℂ) = (cRdTrunc Q r d : ℂ) := by
  rw [funext (taylorCoeff_u_HscrTrunc_eq_poly Q hr hR), iteratedDeriv_sum_pow_zero_div_factorial,
    ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hd1, hdr⟩) hnot]

/-- Finite-order row-sum identity: for every truncation $(Q, R)$ with $2 \le r \le R$,
$\sum_{d=1}^{r-1} \mathrm{Re}\,[u^{r-1} y^d]\mathscr{H}_{Q,R}(u, y) =
\mathrm{Re}\,[u^{r-1}]\mathcal{H}_{Q,R}(u)$. -/
theorem sum_HscrTrunc_taylorCoeff_eq_HcalTrunc (Q : ℕ) {r R : ℕ} (hr : 2 ≤ r) (hR : r ≤ R) :
    ∑ d ∈ Finset.Icc 1 (r - 1),
        (iteratedDeriv d (fun y ↦ iteratedDeriv (r - 1) (fun u ↦ HscrTrunc Q R u y) 0 /
            ((r - 1).factorial : ℂ)) 0 / (d.factorial : ℂ)).re =
      (iteratedDeriv (r - 1) (HcalTrunc Q R) 0 / ((r - 1).factorial : ℂ)).re := by
  have heval := taylorCoeff_u_HscrTrunc_eq_poly Q hr hR 1
  simp only [HscrTrunc_eval_one_right, one_pow, mul_one] at heval
  have hre := congrArg Complex.re heval
  rw [← Complex.ofReal_sum, Complex.ofReal_re] at hre; rw [hre]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd
  rw [taylorCoeff_u_y_HscrTrunc_eq Q hr hR hd.1 hd.2, Complex.ofReal_re]

/-- Finite-order first-column hook identity: for every truncation $(Q, R)$ with $2 \le r \le R$,
$\mathrm{Re}\,[u^{r-1} y^1]\mathscr{H}_{Q,R}(u, y) = \sum_{q=1}^Q a_{r-1}(q)$. -/
theorem HscrTrunc_taylorCoeff_one_eq_sum_a_coeff (Q : ℕ) {r R : ℕ} (hr : 2 ≤ r) (hR : r ≤ R) :
    (iteratedDeriv 1 (fun y ↦ iteratedDeriv (r - 1) (fun u ↦ HscrTrunc Q R u y) 0 /
        ((r - 1).factorial : ℂ)) 0 / (Nat.factorial 1 : ℂ)).re =
      ∑ q ∈ Finset.Icc 1 Q, a_coeff (r - 1) q := by
  rw [taylorCoeff_u_y_HscrTrunc_eq Q hr hR le_rfl (by omega), Complex.ofReal_re]
  dsimp only [cRdTrunc]; rw [Finset.powersetCard_one, Finset.sum_map]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hanti : (({q} : Finset ℕ).finsuppAntidiag (r - 1)).filter
      (fun x ↦ ∀ i ∈ ({q} : Finset ℕ), 1 ≤ x i) = {Finsupp.single q (r - 1)} := by
    ext e; simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag, Finset.sum_singleton,
      Finset.mem_singleton, forall_eq]
    refine ⟨fun ⟨⟨heq, hsub⟩, _⟩ ↦ ?_, fun h ↦ ?_⟩
    · ext x; rw [Finsupp.single_apply]; split_ifs with hqx
      · exact hqx ▸ heq
      · exact Finsupp.notMem_support_iff.mp fun hx ↦ hqx (Finset.mem_singleton.mp (hsub hx)).symm
    · subst h; exact ⟨⟨by simp, Finsupp.support_single_subset⟩, by simp; omega⟩
  change ∑ e ∈ (({q} : Finset ℕ).finsuppAntidiag (r - 1)).filter
      (fun x ↦ ∀ i ∈ ({q} : Finset ℕ), 1 ≤ x i),
      ∏ x ∈ ({q} : Finset ℕ), a_coeff (e x) x = a_coeff (r - 1) q
  rw [hanti, Finset.sum_singleton, Finset.prod_singleton, Finsupp.single_eq_same]

/-- Convergence of the truncated doubly graded coefficients: for $2 \le r \le R$ and every
$d \in \mathbb{N}$ (in particular $1 \le d \le r - 1$),
$\mathrm{Re}\,[u^{r-1} y^d]\mathscr{H}_{Q,R}(u, y) \to C_{r,d}$ as $Q \to \infty$. -/
theorem tendsto_HscrTrunc_taylorCoeff_C_rd {r R : ℕ} (hr : 2 ≤ r) (hR : r ≤ R) (d : ℕ) :
    Tendsto (fun Q : ℕ ↦ (iteratedDeriv d
        (fun y ↦ iteratedDeriv (r - 1) (fun u ↦ HscrTrunc Q R u y) 0 /
          ((r - 1).factorial : ℂ)) 0 / (d.factorial : ℂ)).re) atTop (𝓝 (C_rd r d)) := by
  let F : ℕ → ℂ → ℂ → ℂ := fun Q u y ↦ ∏ q ∈ Finset.range Q, (1 + y * B_fun (q + 1) u)
  have hF_compact : TendstoUniformlyOn (fun Q (p : ℂ × ℂ) ↦ F Q p.1 p.2) (fun p ↦ Hscr p.1 p.2)
      atTop (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp
      hasProdLocallyUniformlyOn_Hscr.tendstoLocallyUniformlyOn_finsetRange _ (Set.subset_univ _)
      ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1))
  have hF_diff : ∀ Q : ℕ, ∀ y : ℂ, Differentiable ℂ (fun u ↦ F Q u y) := fun _ y ↦
    differentiable_finset_prod _ fun q _ ↦
      (differentiable_const 1).add ((differentiable_B_fun_succ q).const_mul y)
  have hG_unif : TendstoUniformlyOn
      (fun Q y ↦ iteratedDeriv (r - 1) (fun u ↦ F Q u y) 0 / ((r - 1).factorial : ℂ))
      (fun y ↦ iteratedDeriv (r - 1) (fun u ↦ Hscr u y) 0 / ((r - 1).factorial : ℂ))
      atTop (Metric.closedBall (0 : ℂ) 1) :=
    tendstoUniformlyOn_taylorCoeff_of_tendstoUniformlyOn zero_lt_one hF_compact
      (Eventually.of_forall fun Q y _ ↦ (hF_diff Q y).differentiableOn)
      (fun y _ ↦ (differentiable_Hscr_left y).differentiableOn) (r - 1)
  have hG_eq : (fun Q y ↦ iteratedDeriv (r - 1) (fun u ↦ F Q u y) 0 / ((r - 1).factorial : ℂ)) =
      fun Q y ↦ iteratedDeriv (r - 1) (fun u ↦ HscrTrunc Q R u y) 0 / ((r - 1).factorial : ℂ) := by
    ext Q y; rw [taylorCoeff_u_HscrTrunc_eq_prod_B_fun Q (by omega) y]
    congr 2; ext u; exact (prod_Icc_one_eq_prod_range Q fun q ↦ 1 + y * B_fun q u).symm
  have hG_loc : TendstoLocallyUniformlyOn
      (fun Q y ↦ iteratedDeriv (r - 1) (fun u ↦ HscrTrunc Q R u y) 0 / ((r - 1).factorial : ℂ))
      (fun y ↦ iteratedDeriv (r - 1) (fun u ↦ Hscr u y) 0 / ((r - 1).factorial : ℂ))
      atTop (Metric.ball (0 : ℂ) 1) := by
    have hunif_ball := hG_unif.mono (Metric.ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))
    rw [hG_eq] at hunif_ball; exact hunif_ball.tendstoLocallyUniformlyOn
  have hG_diff : ∀ Q : ℕ, DifferentiableOn ℂ
      (fun y ↦ iteratedDeriv (r - 1) (fun u ↦ HscrTrunc Q R u y) 0 / ((r - 1).factorial : ℂ))
      (Metric.ball (0 : ℂ) 1) := fun Q ↦ by
    rw [funext (taylorCoeff_u_HscrTrunc_eq_poly Q hr hR)]
    exact (Differentiable.fun_sum fun j _ ↦
      (differentiable_id.pow j).const_mul _).differentiableOn
  have htend_c := tendsto_taylorCoeff_of_tendstoLocallyUniformlyOn Metric.isOpen_ball
    (Metric.mem_ball_self zero_lt_one) hG_loc (Eventually.of_forall hG_diff) d
  rw [C_rd_def]; exact (Complex.continuous_re.tendsto _).comp htend_c

/-- Convergence of the truncated doubly graded coefficients on the triangular domain
$2 \le r \le R$, $1 \le d \le r - 1$ to the depth-$d$ partition sum
$\sum_{\nu \vdash r-1,\, \ell(\nu) = d} C_\nu$. -/
theorem tendsto_HscrTrunc_taylorCoeff_sum_C_nu {r d R : ℕ} (hr : 2 ≤ r) (hR : r ≤ R)
    (hd1 : 1 ≤ d) (hdr : d ≤ r - 1) :
    Tendsto (fun Q : ℕ ↦ (iteratedDeriv d
        (fun y ↦ iteratedDeriv (r - 1) (fun u ↦ HscrTrunc Q R u y) 0 /
          ((r - 1).factorial : ℂ)) 0 / (d.factorial : ℂ)).re) atTop
      (𝓝 (∑ ν ∈ Finset.univ.filter (fun ν : (r - 1).Partition ↦ ν.parts.card = d), C_nu ν)) := by
  rw [← C_rd_eq_sum_C_nu hr hd1 hdr]; exact tendsto_HscrTrunc_taylorCoeff_C_rd hr hR d

/-- Convergence of the finite-$Q$ first-column partial sums $\sum_{q=1}^Q a_{r-1}(q)$ to
Segovia's hook constant $\rho_r = C_{r,1}$ for every $r \ge 2$. -/
theorem tendsto_sum_a_coeff_rho_hook {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun Q : ℕ ↦ ∑ q ∈ Finset.Icc 1 Q, a_coeff (r - 1) q) atTop (𝓝 (rho_hook r)) := by
  have htend := tendsto_HscrTrunc_taylorCoeff_C_rd (R := r) hr le_rfl 1
  simp_rw [HscrTrunc_taylorCoeff_one_eq_sum_a_coeff _ hr le_rfl] at htend
  rwa [C_rd_one_eq_rho_hook hr] at htend

/-- The finite-$Q$ truncated $u = 1$ column product
$\mathscr{H}_Q(1, y) = \prod_{q=1}^Q (1 + y b_q)$. -/
noncomputable def colTrunc (Q : ℕ) (y : ℂ) : ℂ :=
  ∏ q ∈ Finset.Icc 1 Q, (1 + y * (b_seq q : ℂ))

/-- Unfolded definition of `colTrunc`. -/
theorem colTrunc_def (Q : ℕ) (y : ℂ) :
    colTrunc Q y = ∏ q ∈ Finset.Icc 1 Q, (1 + y * (b_seq q : ℂ)) := by rfl

/-- At $Q = 0$, `colTrunc 0 y = 1`. -/
@[simp] theorem colTrunc_zero_left (y : ℂ) : colTrunc 0 y = 1 := by simp [colTrunc_def]

/-- At $y = 0$, `colTrunc Q 0 = 1`. -/
@[simp] theorem colTrunc_zero_right (Q : ℕ) : colTrunc Q 0 = 1 := by simp [colTrunc_def]

/-- Exact finite elementary symmetric polynomial coefficient of `colTrunc Q`: for all
$Q, d \in \mathbb{N}$,
$[y^d]\prod_{q=1}^Q (1 + y b_q) = \sum_{S \subseteq \{1,\dots,Q\},\, |S|=d} \prod_{q \in S} b_q$.
-/
theorem taylorCoeff_colTrunc_eq_powersetCard (Q d : ℕ) :
    iteratedDeriv d (colTrunc Q) 0 / (d.factorial : ℂ) =
      ∑ s ∈ (Finset.Icc 1 Q).powersetCard d, ∏ q ∈ s, (b_seq q : ℂ) := by
  have hpoly : colTrunc Q = fun y : ℂ ↦ ∑ j ∈ Finset.range ((Finset.Icc 1 Q).card + 1),
      (∑ s ∈ (Finset.Icc 1 Q).powersetCard j, ∏ q ∈ s, (b_seq q : ℂ)) * y ^ j := by
    ext y; rw [colTrunc_def]; exact prod_one_add_mul_eq_sum_powersetCard _ _ y
  rw [hpoly, iteratedDeriv_sum_pow_zero_div_factorial]
  by_cases hdQ : d ∈ Finset.range ((Finset.Icc 1 Q).card + 1)
  · exact ite_eq_left_iff.mpr fun hnot ↦ absurd hdQ hnot
  · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hdQ]
    rw [Finset.mem_range, not_lt] at hdQ
    rw [Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty]

private lemma tendstoLocallyUniformlyOn_colTrunc :
    TendstoLocallyUniformlyOn colTrunc (Hscr 1) atTop Set.univ := by
  have heq : colTrunc = fun Q y ↦ ∏ q ∈ Finset.range Q, (1 + y * (b_seq (q + 1) : ℂ)) := by
    ext Q y; rw [colTrunc_def, prod_Icc_one_eq_prod_range]
  rw [heq]
  have hinj := hasProdLocallyUniformlyOn_Hscr.tendstoLocallyUniformlyOn_finsetRange
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at hinj ⊢
  intro K _ hK
  have hunif := hinj (({(1 : ℂ)} : Set ℂ) ×ˢ K) (Set.subset_univ _) (isCompact_singleton.prod hK)
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢; intro ε hε
  filter_upwards [hunif ε hε] with Q hQ y hy
  have hval := hQ ((1 : ℂ), y) ⟨rfl, hy⟩
  have hprod_b : ∏ q ∈ Finset.range Q, (1 + y * B_fun (q + 1) 1) =
      ∏ q ∈ Finset.range Q, (1 + y * (b_seq (q + 1) : ℂ)) :=
    Finset.prod_congr rfl fun q _ ↦ by rw [B_fun_one_eq_b_seq (by omega)]
  simpa only [hprod_b] using hval

/-- Convergence of the truncated column coefficients $[y^d]\mathscr{H}_Q(1, y)$ to $S_d$ as
$Q \to \infty$ for all $d \in \mathbb{N}$. -/
theorem tendsto_colTrunc_taylorCoeff_S_col (d : ℕ) :
    Tendsto (fun Q : ℕ ↦ (iteratedDeriv d (colTrunc Q) 0 / (d.factorial : ℂ)).re)
      atTop (𝓝 (S_col d)) := by
  have hdiff : ∀ Q : ℕ, DifferentiableOn ℂ (colTrunc Q) Set.univ := fun Q ↦ by
    rw [funext fun y ↦ colTrunc_def Q y]
    exact (differentiable_finset_prod _ fun _ _ ↦
      (differentiable_const 1).add (differentiable_id.mul_const _)).differentiableOn
  have htend_c := tendsto_taylorCoeff_of_tendstoLocallyUniformlyOn isOpen_univ (Set.mem_univ 0)
    tendstoLocallyUniformlyOn_colTrunc (Eventually.of_forall hdiff) d
  rw [← S_col_eq_taylor_y_all d] at htend_c
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto (S_col d : ℂ)).comp htend_c

/-- Agreement of the two procedures for $S_d$ ($d \ge 1$): the finite elementary symmetric
polynomial $[y^d]\mathscr{H}_Q(1, y)$ converges as $Q \to \infty$ to the $d$-th column sum
$\sum_{r \ge d+1} C_{r,d} = S_d$. -/
theorem tendsto_colTrunc_taylorCoeff_tsum_C_rd {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun Q : ℕ ↦ (iteratedDeriv d (colTrunc Q) 0 / (d.factorial : ℂ)).re)
      atTop (𝓝 (∑' r : ℕ, C_rd (r + d + 1) d)) := by
  rw [← S_col_of_pos hd]; exact tendsto_colTrunc_taylorCoeff_S_col d

/-- Evaluation of the truncated column product at $y = 1$ converges to
$e^\gamma = \sum_{d \ge 0} S_d$ as $Q \to \infty$. -/
theorem tendsto_colTrunc_one_exp_eulerMascheroni :
    Tendsto (fun Q : ℕ ↦ colTrunc Q 1) atTop (𝓝 (Real.exp Real.eulerMascheroniConstant : ℂ)) ∧
      Tendsto (fun Q : ℕ ↦ (colTrunc Q 1).re) atTop (𝓝 (∑' d : ℕ, S_col d)) := by
  have htend_c := tendstoLocallyUniformlyOn_colTrunc.tendsto_at (Set.mem_univ (1 : ℂ))
  rw [Hscr_one_one_eq_exp_eulerMascheroni] at htend_c
  refine ⟨htend_c, ?_⟩; rw [tsum_S_col_eq_exp_eulerMascheroni]
  simpa only [Function.comp_def, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp htend_c

end TruncatedDoublyGradedAndColumns

section FiniteNRecursiveDiagonalAndSynthesis
/-- The degree-$R$ truncated finite-$n$ diagonal product
$\prod_{q=1}^n \bigl(1 + z \sum_{k=0}^{R-1} \frac{u^k}{(k+1)!\, q^{k+1}}\bigr)$. -/
noncomputable def diagTruncProd (n R : ℕ) (u z : ℂ) : ℂ :=
  ∏ q ∈ Finset.Icc 1 n,
    (1 + z * ∑ k ∈ Finset.range R, u ^ k / (((k + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1)))

/-- Unfolded definition of `diagTruncProd`. -/
theorem diagTruncProd_def (n R : ℕ) (u z : ℂ) : diagTruncProd n R u z = ∏ q ∈ Finset.Icc 1 n,
    (1 + z * ∑ k ∈ Finset.range R, u ^ k / (((k + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1))) := by rfl

/-- At $n = 0$, `diagTruncProd 0 R u z = 1`. -/
@[simp] theorem diagTruncProd_zero_left (R : ℕ) (u z : ℂ) : diagTruncProd 0 R u z = 1 := by
  simp [diagTruncProd_def]

/-- Factor-by-factor multiplicative recursion updating `diagTruncProd` from $n$ to $n + 1$. -/
theorem diagTruncProd_succ (n R : ℕ) (u z : ℂ) : diagTruncProd (n + 1) R u z =
    diagTruncProd n R u z * (1 + z * ∑ k ∈ Finset.range R,
      u ^ k / (((k + 1).factorial : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (k + 1))) := by
  rw [diagTruncProd_def, diagTruncProd_def, Icc_one_succ n,
    Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]

private lemma taylorCoeff_phi_explicit {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    iteratedDeriv k (phi q) 0 / (k.factorial : ℂ) =
      1 / (((k + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1)) := by
  let c : ℕ → ℂ := fun j ↦ 1 / (((j + 1).factorial : ℂ) * (q : ℂ) ^ (j + 1))
  have hc : Summable fun j : ℕ ↦ ‖c j‖ * (1 : ℝ) ^ j := by
    refine (Real.summable_pow_div_factorial 1).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
    simp only [c, one_pow, mul_one, norm_div, norm_one, norm_mul, Complex.norm_natCast, norm_pow]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ (j + 1) := one_le_pow₀ (by exact_mod_cast hq)
    have hfac : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ j))
    have hden : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) * (q : ℝ) ^ (j + 1) :=
      (mul_one (j.factorial : ℝ)).symm.le.trans (mul_le_mul hfac hq1 zero_le_one (by positivity))
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos j)) hden
  have heq : phi q = fun u : ℂ ↦ ∑' j : ℕ, c j * u ^ j := by
    ext u; rw [phi_def]; exact tsum_congr fun j ↦ by dsimp only [c]; rw [one_div_mul_eq_div]
  rw [heq]; exact iteratedDeriv_tsum_pow_div_factorial zero_lt_one hc k
private lemma truncFactor_eq_sum_pow {R : ℕ} (hR : 1 ≤ R) (q : ℕ) (z u : ℂ) :
    1 + z * ∑ j ∈ Finset.range R, u ^ j / (((j + 1).factorial : ℂ) * (q : ℂ) ^ (j + 1)) =
      ∑ j ∈ Finset.range R,
        (if j = 0 then 1 + z / (q : ℂ)
         else z / (((j + 1).factorial : ℂ) * (q : ℂ) ^ (j + 1))) * u ^ j := by
  have hsplit : Finset.range R = insert 0 (Finset.Icc 1 (R - 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), mul_add, Finset.mul_sum]
  simp only [↓reduceIte, pow_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, pow_one,
    one_mul, mul_one, add_assoc, mul_one_div]
  congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : j ≠ 0 := by rw [Finset.mem_Icc] at hj; omega
  simp only [hj0, ↓reduceIte]; ring

/-- Exact degree-$R$ truncation extraction of $D_r(n; z)$: for $1 \le r \le R$, only terms through
degree $r - 1 < R$ are needed in each factor, so
$D_r(n; z) = [u^{r-1}]\mathrm{diagTruncProd}_{n,R}(u, z)$. -/
theorem diagPoly_eq_taylorCoeff_diagTruncProd {r R : ℕ} (hr : 1 ≤ r) (hR : r ≤ R)
    (n : ℕ) (z : ℂ) : diagPoly r n z =
      iteratedDeriv (r - 1) (fun u ↦ diagTruncProd n R u z) 0 / ((r - 1).factorial : ℂ) := by
  rw [diagPoly_eq_taylorCoeff hr n z,
    show (fun u ↦ diagTruncProd n R u z) = fun u ↦ ∏ q ∈ Finset.Icc 1 n,
      (1 + z * ∑ k ∈ Finset.range R, u ^ k / (((k + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1))) from
      funext fun u ↦ diagTruncProd_def n R u z]
  refine taylorCoeff_finset_prod_congr_of_le (Finset.Icc 1 n) (r - 1)
    (fun q _ ↦ contDiffAt_const.add (contDiffAt_const.mul (contDiff_phi q).contDiffAt))
    (fun _ _ ↦ contDiffAt_const.add (contDiffAt_const.mul
      (ContDiffAt.sum fun k _ ↦ ((contDiff_id.pow k).div_const _).contDiffAt)))
    fun q hq k hk ↦ ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hkR : k ∈ Finset.range R := Finset.mem_range.mpr (by omega)
  rw [funext (truncFactor_eq_sum_pow (by omega) q z), iteratedDeriv_sum_pow_zero_div_factorial,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hkR hnot]
  cases k with
  | zero => simp [iteratedDeriv_zero, phi_zero, div_eq_mul_inv]
  | succ k' =>
    rw [taylorCoeff_one_add_const_mul_succ (contDiff_phi q) z k',
      taylorCoeff_phi_explicit hq1 (k' + 1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, mul_one_div]

private lemma differentiable_diagTruncProd_left (n R : ℕ) (z : ℂ) :
    Differentiable ℂ (fun u ↦ diagTruncProd n R u z) := by
  rw [funext fun u ↦ diagTruncProd_def n R u z]
  exact differentiable_finset_prod _ fun _ _ ↦ (differentiable_const 1).add
    ((Differentiable.fun_sum fun k _ ↦ (differentiable_id.pow k).div_const _).const_mul z)

/-- Coefficient-level recursive update of $D_r(n; z)$ from $n$ to $n + 1$, using only
$D_1(n; z), \dots, D_r(n; z)$ and the truncated factor coefficients up to degree $r - 1$. -/
theorem diagPoly_succ_rec {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (z : ℂ) : diagPoly r (n + 1) z =
    ∑ k ∈ Finset.range r, diagPoly (r - k) n z *
      (if k = 0 then 1 + z / ((n + 1 : ℕ) : ℂ)
       else z / (((k + 1).factorial : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (k + 1))) := by
  rw [diagPoly_eq_taylorCoeff_diagTruncProd hr le_rfl (n + 1) z]
  have hstep : (fun u ↦ diagTruncProd (n + 1) r u z) = (fun u ↦ diagTruncProd n r u z) *
      fun u ↦ 1 + z * ∑ k ∈ Finset.range r,
        u ^ k / (((k + 1).factorial : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (k + 1)) :=
    funext fun u ↦ diagTruncProd_succ n r u z
  have hcd1 : ContDiffAt ℂ ((r - 1 : ℕ) : WithTop ℕ∞) (fun u ↦ diagTruncProd n r u z) 0 :=
    (differentiable_diagTruncProd_left n r z).contDiff.contDiffAt.of_le le_top
  have hcd2 : ContDiffAt ℂ ((r - 1 : ℕ) : WithTop ℕ∞) (fun u : ℂ ↦ 1 + z * ∑ k ∈ Finset.range r,
      u ^ k / (((k + 1).factorial : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (k + 1))) 0 :=
    (contDiffAt_const.add (contDiffAt_const.mul
      (ContDiffAt.sum fun k _ ↦ ((contDiff_id.pow k).div_const _).contDiffAt))).of_le le_top
  rw [hstep, iteratedDeriv_mul hcd1 hcd2, Finset.sum_div, show r - 1 + 1 = r by omega]
  let c : ℕ → ℂ := fun j ↦ if j = 0 then 1 + z / ((n + 1 : ℕ) : ℂ)
    else z / (((j + 1).factorial : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (j + 1))
  have hpoly2 : (fun u : ℂ ↦ 1 + z * ∑ j ∈ Finset.range r,
      u ^ j / (((j + 1).factorial : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (j + 1))) =
      fun u : ℂ ↦ ∑ j ∈ Finset.range r, c j * u ^ j := funext (truncFactor_eq_sum_pow hr (n + 1) z)
  have hreindex : ∑ i ∈ Finset.range r,
        (((r - 1).choose i : ℂ) * iteratedDeriv i (fun u ↦ diagTruncProd n r u z) 0 *
          iteratedDeriv (r - 1 - i) (fun u ↦ ∑ j ∈ Finset.range r, c j * u ^ j) 0) /
          ((r - 1).factorial : ℂ) =
      ∑ k ∈ Finset.range r,
        (((r - 1).choose (r - 1 - k) : ℂ) *
          iteratedDeriv (r - 1 - k) (fun u ↦ diagTruncProd n r u z) 0 *
          iteratedDeriv k (fun u ↦ ∑ j ∈ Finset.range r, c j * u ^ j) 0) /
          ((r - 1).factorial : ℂ) := by
    rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; rw [show r - 1 - (r - 1 - k) = k by omega]
  rw [hpoly2, hreindex]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; have hkr : k ≤ r - 1 := by omega
  have hch : ((r - 1).choose (r - 1 - k) : ℂ) * ((r - 1 - k).factorial : ℂ) * (k.factorial : ℂ) =
      ((r - 1).factorial : ℂ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le (r - 1) k)
    rw [Nat.sub_sub_self hkr] at hnat; exact_mod_cast hnat
  have hf1 : ((r - 1 - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch0 : ((r - 1).choose (r - 1 - k) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le _ _)).ne'
  have hsplit_div : (((r - 1).choose (r - 1 - k) : ℂ) *
        iteratedDeriv (r - 1 - k) (fun u ↦ diagTruncProd n r u z) 0 *
        iteratedDeriv k (fun u ↦ ∑ j ∈ Finset.range r, c j * u ^ j) 0) /
        ((r - 1).factorial : ℂ) =
      (iteratedDeriv (r - 1 - k) (fun u ↦ diagTruncProd n r u z) 0 /
        ((r - 1 - k).factorial : ℂ)) *
      (iteratedDeriv k (fun u ↦ ∑ j ∈ Finset.range r, c j * u ^ j) 0 / (k.factorial : ℂ)) := by
    rw [← hch]; field_simp [hf1, hf2, hch0]
  rw [hsplit_div, show r - 1 - k = (r - k) - 1 by omega,
    ← diagPoly_eq_taylorCoeff_diagTruncProd (by omega) (by omega) n z,
    iteratedDeriv_sum_pow_zero_div_factorial,
    ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot]

/-- Three independent routes to the fixed-excess diagonal constant $C_r$ ($r \ge 2$):
(1) coefficient extraction from $\mathcal{H}(u)$ and its finite-$Q$ truncated product limit,
(2) summation of the partition contributions $C_\nu$ over $\nu \vdash r - 1$, and
(3) the finite-$n$ unweighted and logarithmically weighted limits $D_r(n; 1) / n \to C_r$ and
$A_r(n) / (n \log \log n) \to C_r$. -/
theorem three_routes_C_const {r : ℕ} (hr : 2 ≤ r) :
    C_const r = (iteratedDeriv (r - 1) Hcal 0 / ((r - 1).factorial : ℂ)).re ∧
      (∀ ⦃R : ℕ⦄, r ≤ R → Tendsto
        (fun Q : ℕ ↦ (iteratedDeriv (r - 1) (HcalTrunc Q R) 0 / ((r - 1).factorial : ℂ)).re)
        atTop (𝓝 (C_const r))) ∧
      C_const r = ∑ ν : (r - 1).Partition, C_nu ν ∧
      Tendsto (fun n : ℕ ↦ diagMass r n / (n : ℝ)) atTop (𝓝 (C_const r)) ∧
      Tendsto (fun n : ℕ ↦ A r n / ((n : ℝ) * Real.log (Real.log (n : ℝ))))
        atTop (𝓝 (C_const r)) :=
  ⟨C_const_def r, fun _ hR ↦ tendsto_HcalTrunc_taylorCoeff_C_const (by omega) hR,
   C_const_eq_sum_C_nu hr, tendsto_diagMass_div_nat (by omega), tendsto_A_div (by omega)⟩

/-- Summary of the finite-$n$ part-count distribution check ($r \ge 1$): exact point masses
$\mathbb{P}(I_{n,r} = i) = E_{i,i+r-1}(n) / D_r(n; 1)$ ($n \ge 1$) together with
$\mathbb{E}[I_{n,r}] - \log n = O(1)$ and $\mathrm{Var}(I_{n,r}) - \log n = O(1)$. -/
theorem finite_n_partMeasure_checks {r : ℕ} (hr : 1 ≤ r) :
    (∀ n i : ℕ, 1 ≤ n → (partMeasure r n).real {i} = E i (i + r - 1) n / diagMass r n) ∧
      ((fun n : ℕ ↦ (∫ i : ℕ, (i : ℝ) ∂partMeasure r n) - Real.log (n : ℝ)) =O[atTop]
        (1 : ℕ → ℝ)) ∧
      ((fun n : ℕ ↦ variance (Nat.cast : ℕ → ℝ) (partMeasure r n) - Real.log (n : ℝ)) =O[atTop]
        (1 : ℕ → ℝ)) := by
  refine ⟨fun n i hn ↦ ?_, expect_partMeasure_sub_log_isBigO hr,
    variance_partMeasure_sub_log_isBigO hr⟩
  rw [partMeasure_of_one_le hr hn, Measure.real_def,
    PMF.toMeasure_apply_singleton _ i (MeasurableSet.singleton i),
    partDist_apply_toReal n r hr (Or.inr hn)]

end FiniteNRecursiveDiagonalAndSynthesis

end Papers.arxiv_2608_22561
