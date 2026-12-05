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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2608_22561.AnalyticTools
public import Papers.arxiv_2608_22561.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Partition Refinement and Non-Hook Corrections

Formalizes Section 4 of `arXiv:2608.22561v1`, *Young-lattice diagonals and a doubly graded
multiple-zeta decomposition of $e^\gamma$* by Ricardo Gómez-Aíza:

## Main declarations

* Expansion of the individual factors of $\mathcal{H}(u)$ in terms of $a_k(q)$ and the infinite
  product representation $\mathcal{H}(u) = \prod_{q \ge 1} (1 + \sum_{k \ge 1} a_k(q) u^k)$.
* Absolute convergence, strict positivity, and distinct-permutation ordered-series representation
  of the partition contributions $C_\nu$.
* Partition decomposition $C_r = \sum_{\nu \vdash r-1} C_\nu$, positivity $C_r > 0$ for $r \ge 1$,
  and the bijective correspondence with Young-shape families $(\nu_1 + 1, \dots, \nu_d + 1, 1^m)$.
* Evaluation of the hook contribution $C_{(r-1)} = \rho_r$ via partial fractions and Riemann zeta
  values, and isolation of the non-hook remainder $C_r - \rho_r = \sum_{\ell(\nu) \ge 2} C_\nu$.
* Exact closed-form evaluations of $C_r$ and all individual pieces $C_\nu$ for $r = 2, 3, 4, 5$.

## Source correspondence

Compiled from `GomezYoungLattice.tex` (`arXiv:2608.22561v1`),
lines 1141–1469.

## Formalization Notes

None.
-/

public section

open Filter Finset Set
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2608_22561

section SingleFactorAndProduct

private lemma summable_phi_term {q : ℕ} (hq : 1 ≤ q) (u : ℂ) :
    Summable fun k : ℕ ↦ u ^ k / (((k + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp := Real.summable_pow_div_factorial (‖u‖ / (q : ℝ))
  refine Summable.of_norm (hexp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
  rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
  have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k))
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  calc ‖u‖ ^ k / (((k + 1).factorial : ℝ) * (q : ℝ) ^ (k + 1))
      = (‖u‖ / (q : ℝ)) ^ k / (((k + 1).factorial : ℝ) * (q : ℝ)) := by
        rw [div_pow, pow_succ (q : ℝ) k]; field_simp [hq_pos.ne']
    _ ≤ (‖u‖ / (q : ℝ)) ^ k / ((k.factorial : ℝ) * 1) := by gcongr
    _ = (‖u‖ / (q : ℝ)) ^ k / (k.factorial : ℝ) := by rw [mul_one]

/-- Power-series expansion of an individual factor of $\mathcal{H}(u)$ in terms of $a_k(q)$. -/
theorem hcalFactor_eq_one_add_tsum {q : ℕ} (hq : 1 ≤ q) (u : ℂ) :
    ((q : ℂ) / ((q : ℂ) + 1)) * (1 + phi q u) =
      1 + ∑' k : ℕ, (a_coeff (k + 1) q : ℂ) * u ^ (k + 1) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  rw [phi_def, (summable_phi_term hq u).tsum_eq_zero_add]
  simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, pow_one, one_mul]
  have hlead : ((q : ℂ) / ((q : ℂ) + 1)) * (1 + 1 / (q : ℂ)) = 1 := by field_simp [hq0, hq1]
  calc ((q : ℂ) / ((q : ℂ) + 1)) * (1 + (1 / (q : ℂ) +
          ∑' k : ℕ, u ^ (k + 1) / (((k + 1 + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1 + 1))))
      = ((q : ℂ) / ((q : ℂ) + 1)) * (1 + 1 / (q : ℂ)) + ((q : ℂ) / ((q : ℂ) + 1)) *
          ∑' k : ℕ, u ^ (k + 1) / (((k + 2).factorial : ℂ) * (q : ℂ) ^ (k + 2)) := by ring
    _ = 1 + ∑' k : ℕ, ((q : ℂ) / ((q : ℂ) + 1)) *
          (u ^ (k + 1) / (((k + 2).factorial : ℂ) * (q : ℂ) ^ (k + 2))) := by
        rw [hlead, ← tsum_mul_left]
    _ = 1 + ∑' k : ℕ, (a_coeff (k + 1) q : ℂ) * u ^ (k + 1) := by
        congr 1; refine tsum_congr fun k ↦ ?_
        rw [a_coeff_def]; push_cast
        have hfac : ((k + 1 + 1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [pow_succ (q : ℂ) (k + 1)]; field_simp [hq0, hq1, hfac, pow_ne_zero (k + 1) hq0]

/-- Infinite-product representation of $\mathcal{H}(u)$ in terms of the coefficients $a_k(q)$. -/
theorem Hcal_eq_tprod_one_add_ak (u : ℂ) :
    Hcal u = ∏' q : ℕ, (1 + ∑' k : ℕ, (a_coeff (k + 1) (q + 1) : ℂ) * u ^ (k + 1)) := by
  rw [Hcal_def]; refine tprod_congr fun q ↦ ?_
  have h := hcalFactor_eq_one_add_tsum (q := q + 1) (by omega) u
  rwa [show ((q + 1 : ℕ) : ℂ) = (q : ℂ) + 1 by push_cast; rfl,
    show (q : ℂ) + 1 + 1 = (q : ℂ) + 2 by ring] at h

end SingleFactorAndProduct

section PartitionContributionProperties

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
  calc 1 / (((k + 1 + 1).factorial : ℝ) * ((q : ℝ) + 1) ^ (k + 1) * ((q : ℝ) + 2)) * r ^ (k + 1)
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
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; dsimp only
    rw [hexp0.tsum_eq_zero_add]; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith
  calc ∑' k : ℕ, |a_coeff (k + 1) (q + 1)| * r ^ (k + 1)
      ≤ ∑' k : ℕ, (1 / ((q : ℝ) + 1) ^ 2) * (r ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
        (summable_a_coeff_pow hr q).tsum_le_tsum (a_coeff_mul_pow_le hr q) (hexp1.mul_left _)
    _ = (1 / ((q : ℝ) + 1) ^ 2) * ∑' k : ℕ, r ^ (k + 1) / ((k + 1).factorial : ℝ) := tsum_mul_left
    _ ≤ (1 / ((q : ℝ) + 1) ^ 2) * Real.exp r := mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = Real.exp r * (1 / ((q : ℝ) + 1) ^ 2) := mul_comm _ _
private lemma summable_a_coeff {k : ℕ} (hk : 1 ≤ k) :
    Summable fun q : ℕ ↦ a_coeff k (q + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine summable_inv_add_one_sq.of_nonneg_of_le (fun _ ↦ (a_coeff_pos (by omega)).le) fun q ↦ ?_
  have h := a_coeff_mul_pow_le zero_le_one q j
  rw [abs_of_pos (a_coeff_pos (by omega)), one_pow, mul_one] at h
  have hdiv : (1 : ℝ) / ((j + 1).factorial : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.factorial_pos _)) (by positivity)
  exact h.trans ((mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (mul_one _))

/-- Absolute convergence (summability) of the injective-tuple series defining $C_\nu$. -/
theorem summable_C_nu_series {m : ℕ} (ν : m.Partition) :
    Summable fun q : {q : Fin (ν.parts.sort (· ≥ ·)).length → ℕ // Function.Injective q} ↦
      ∏ s : Fin (ν.parts.sort (· ≥ ·)).length, a_coeff (ν.parts.sort (· ≥ ·))[s] (q.1 s + 1) := by
  let l := ν.parts.sort (· ≥ ·)
  have hl_pos : ∀ s : Fin l.length, 1 ≤ l[s] := fun s ↦
    ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem s.2))
  have hc : ∀ s : Fin l.length, Summable fun n : ℕ ↦ ‖(a_coeff l[s] (n + 1) : ℂ)‖ := fun s ↦
    (summable_a_coeff (hl_pos s)).congr fun _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (a_coeff_pos (by omega)).le]
  have hall : Summable fun q : Fin l.length → ℕ ↦ ∏ s : Fin l.length, a_coeff l[s] (q s + 1) :=
    (summable_norm_finProd hc).congr fun _ ↦ by
      rw [← Complex.ofReal_prod, Complex.norm_real,
        Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (a_coeff_pos (by omega)).le)]
  exact hall.comp_injective Subtype.val_injective

/-- Representation of $C_\nu$ via `permTupleFinset ν` and strictly increasing index sums. -/
theorem C_nu_eq_sum_permTuple {m : ℕ} (ν : m.Partition) :
    C_nu ν = ∑ k ∈ permTupleFinset ν,
      ∑' q : {q : Fin (ν.parts.sort (· ≥ ·)).length → ℕ // StrictMono q},
        ∏ j : Fin (ν.parts.sort (· ≥ ·)).length, a_coeff (k j) (q.1 j + 1) := by
  rw [C_nu_def]
  exact tsum_injective_div_partMultProd_eq_sum_permTuple ν
    (fun k q ↦ a_coeff k (q + 1)) (summable_C_nu_series ν)

/-- Every partition contribution $C_\nu$ is strictly positive. -/
theorem C_nu_pos {m : ℕ} (ν : m.Partition) : 0 < C_nu ν := by
  rw [C_nu_def]
  let l := ν.parts.sort (· ≥ ·)
  let q₀ : {q : Fin l.length → ℕ // Function.Injective q} := ⟨fun s ↦ (s : ℕ), Fin.val_injective⟩
  have hpos : 0 < ∏ s : Fin l.length, a_coeff l[s] (q₀.1 s + 1) :=
    Finset.prod_pos fun _ _ ↦ a_coeff_pos (by omega)
  have hle := (summable_C_nu_series ν).le_tsum q₀ fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ (a_coeff_pos (by omega)).le
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (partMultProd_pos ν))) (lt_of_lt_of_le hpos hle)

/-- For the empty partition of $0$, $C_{\emptyset} = 1$. -/
@[simp] theorem C_nu_indiscrete_zero : C_nu (Nat.Partition.indiscrete 0) = 1 := by
  rw [C_nu_def]; dsimp only
  have hp : (Nat.Partition.indiscrete 0).parts = 0 := Nat.Partition.partition_zero_parts _
  have hmult : partMultProd (Nat.Partition.indiscrete 0) = 1 := by rw [partMultProd_def, hp]; simp
  have hlen : ((Nat.Partition.indiscrete 0).parts.sort (· ≥ ·)).length = 0 := by
    rw [Multiset.length_sort, hp]; simp
  let l := (Nat.Partition.indiscrete 0).parts.sort (· ≥ ·)
  have _ : Unique {q : Fin l.length → ℕ // Function.Injective q} :=
    { default := ⟨fun i ↦ (Fin.cast hlen i).elim0, fun i _ _ ↦ (Fin.cast hlen i).elim0⟩
      uniq := fun _ ↦ Subtype.ext (funext fun i ↦ (Fin.cast hlen i).elim0) }
  rw [hmult, Nat.cast_one, inv_one, one_mul, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  exact Finset.prod_eq_one fun i _ ↦ (Fin.cast hlen i).elim0

end PartitionContributionProperties

section PartitionDecompositionAndShapes
private lemma taylorCoeff_Hcal_eq_ofReal_sum_C_nu (m : ℕ) :
    iteratedDeriv m Hcal 0 / (m.factorial : ℂ) = (((∑ ν : m.Partition, C_nu ν : ℝ) : ℂ)) := by
  rw [show Hcal = fun u : ℂ ↦ ∏' q : ℕ, (1 + ∑' k : ℕ, (a_coeff (k + 1) (q + 1) : ℂ) * u ^ (k + 1))
    from funext Hcal_eq_tprod_one_add_ak]
  rw [iteratedDeriv_tprod_one_add_ofReal_tsum_pow (α := fun k q ↦ a_coeff k (q + 1)) (r := 1)
    zero_lt_one (summable_inv_add_one_sq.mul_left (Real.exp 1))
    (summable_a_coeff_pow zero_le_one) (tsum_a_coeff_pow_le zero_le_one) m]
  exact congrArg Complex.ofReal (Finset.sum_congr rfl fun ν _ ↦ (C_nu_eq_sum_permTuple ν).symm)

/-- The Taylor coefficient $[u^{r-1}]\mathcal{H}(u)$ at $0$ is real and equals `C_const r`. -/
theorem C_const_ofReal_eq_taylorCoeff (r : ℕ) :
    (C_const r : ℂ) = iteratedDeriv (r - 1) Hcal 0 / ((r - 1).factorial : ℂ) := by
  rw [C_const_def, taylorCoeff_Hcal_eq_ofReal_sum_C_nu (r - 1), Complex.ofReal_re]

/-- Partition decomposition $C_r = \sum_{\nu \vdash r-1} C_\nu$ for all $r \ge 1$. -/
theorem C_const_eq_sum_C_nu_of_one_le {r : ℕ} (hr : 1 ≤ r) :
    C_const r = ∑ ν : (r - 1).Partition, C_nu ν := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [C_const_def, Nat.add_sub_cancel, taylorCoeff_Hcal_eq_ofReal_sum_C_nu m, Complex.ofReal_re]

/-- On the main diagonal $r = 1$, $C_1 = 1$. -/
@[simp] theorem C_const_one : C_const 1 = 1 := by
  rw [C_const_eq_sum_C_nu_of_one_le le_rfl]; change ∑ ν : (0 : ℕ).Partition, C_nu ν = 1
  rw [Finset.univ_unique, Finset.sum_singleton,
    show (default : (0 : ℕ).Partition) = Nat.Partition.indiscrete 0 from Subsingleton.elim _ _,
    C_nu_indiscrete_zero]

/-- Partition decomposition $C_r = \sum_{\nu \vdash r-1} C_\nu$ for every $r \ge 2$. -/
theorem C_const_eq_sum_C_nu {r : ℕ} (hr : 2 ≤ r) :
    C_const r = ∑ ν : (r - 1).Partition, C_nu ν := C_const_eq_sum_C_nu_of_one_le (by omega)

/-- Strict positivity of the diagonal constant $C_r > 0$ for every $r \ge 1$. -/
theorem C_const_pos {r : ℕ} (hr : 1 ≤ r) : 0 < C_const r := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · rw [C_const_one]; exact zero_lt_one
  · rw [C_const_eq_sum_C_nu hr2]
    exact lt_of_lt_of_le (C_nu_pos (Nat.Partition.indiscrete (r - 1)))
      (Finset.single_le_sum (fun ν _ ↦ (C_nu_pos ν).le) (Finset.mem_univ _))

private lemma sum_map_succ_add_replicate {k : ℕ} (ν : k.Partition) (m : ℕ) :
    (ν.parts.map (· + 1) + Multiset.replicate m 1).sum = ν.parts.card + m + k := by
  have hmap : (ν.parts.map (· + 1)).sum = ν.parts.sum + ν.parts.card := by
    induction ν.parts using Multiset.induction_on with
    | empty => simp
    | @cons a s ih => simp [ih]; omega
  rw [Multiset.sum_add, hmap, ν.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega

/-- The Young-shape family $(\nu_1 + 1, \dots, \nu_d + 1, 1^m)$ of length $\ell(\nu) + m$ and
excess $k$ associated with a partition $\nu \vdash k$ and multiplicity $m \ge 0$ of unit parts. -/
def diagShapeFamily {k : ℕ} (ν : k.Partition) (m : ℕ) : (ν.parts.card + m + k).Partition :=
  Nat.Partition.ofSums (ν.parts.card + m + k)
    (ν.parts.map (· + 1) + Multiset.replicate m 1) (sum_map_succ_add_replicate ν m)

/-- The multiset of parts of `diagShapeFamily ν m` is `ν.parts.map (· + 1) + replicate m 1`. -/
@[simp] theorem diagShapeFamily_parts {k : ℕ} (ν : k.Partition) (m : ℕ) :
    (diagShapeFamily ν m).parts = ν.parts.map (· + 1) + Multiset.replicate m 1 := by
  rw [diagShapeFamily, Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  intro x hx; rcases Multiset.mem_add.mp hx with h1 | h2
  · rcases Multiset.mem_map.mp h1 with ⟨_, _, rfl⟩; omega
  · rw [Multiset.mem_replicate] at h2; omega

/-- The number of parts of `diagShapeFamily ν m` is `ν.parts.card + m`. -/
theorem diagShapeFamily_card_parts {k : ℕ} (ν : k.Partition) (m : ℕ) :
    (diagShapeFamily ν m).parts.card = ν.parts.card + m := by simp [diagShapeFamily_parts]

/-- The multiplicity of $1$ in `diagShapeFamily ν m` equals $m$. -/
theorem diagShapeFamily_count_one {k : ℕ} (ν : k.Partition) (m : ℕ) :
    (diagShapeFamily ν m).parts.count 1 = m := by
  rw [diagShapeFamily_parts, Multiset.count_add, Multiset.count_replicate_self]
  have h0 : Multiset.count 1 (ν.parts.map (· + 1)) = 0 := Multiset.count_eq_zero.mpr fun hmem ↦ by
    rcases Multiset.mem_map.mp hmem with ⟨a, ha, ha1⟩; have := ν.parts_pos ha; omega
  rw [h0, zero_add]

/-- Every member of `diagShapeFamily ν m` for $\nu \vdash r - 1$ has excess $r - 1$. -/
theorem diagShapeFamily_excess {r : ℕ} (ν : (r - 1).Partition) (m : ℕ) :
    (diagShapeFamily ν m).parts.sum - (diagShapeFamily ν m).parts.card = r - 1 := by
  rw [(diagShapeFamily ν m).parts_sum, diagShapeFamily_card_parts]; omega

private lemma sum_map_pred_of_card_eq {i k : ℕ} (μ : (i + k).Partition)
    (hcard : μ.parts.card = i) : (μ.parts.map (· - 1)).sum = k := by
  have hsum : (μ.parts.map (· - 1)).sum + μ.parts.card = μ.parts.sum := by
    have hpos : ∀ x ∈ μ.parts, 0 < x := fun _ hx ↦ μ.parts_pos hx
    revert hpos; refine Multiset.induction_on μ.parts (by simp) fun a s ih hpos ↦ ?_
    have ha := hpos a (Multiset.mem_cons_self a s)
    have ihs := ih fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]; omega
  have hp := μ.parts_sum; omega

/-- Extracts the excess partition $\nu \vdash k$ from $\mu \vdash i + k$ of length $i$. -/
def excessPartition {i k : ℕ} (μ : (i + k).Partition) (hcard : μ.parts.card = i) : k.Partition :=
  Nat.Partition.ofSums k (μ.parts.map (· - 1)) (sum_map_pred_of_card_eq μ hcard)

/-- Recovering `ν` from `diagShapeFamily ν m` via `excessPartition`. -/
@[simp] theorem excessPartition_diagShapeFamily {k : ℕ} (ν : k.Partition) (m : ℕ) :
    excessPartition (diagShapeFamily ν m) (diagShapeFamily_card_parts ν m) = ν := by
  refine Nat.Partition.ext ?_
  rw [excessPartition, Nat.Partition.ofSums_parts, diagShapeFamily_parts, Multiset.map_add,
    Multiset.filter_add]
  have h1 : ((ν.parts.map (· + 1)).map (· - 1)).filter (· ≠ 0) = ν.parts := by
    rw [Multiset.map_map, show ((· - 1) ∘ (· + 1) : ℕ → ℕ) = id from funext fun _ ↦ rfl,
      Multiset.map_id, Multiset.filter_eq_self]
    exact fun _ hx ↦ (ν.parts_pos hx).ne'
  rw [h1, Multiset.map_replicate]; simp [Multiset.mem_replicate]

private lemma map_succ_excessPartition_add_ones {i k : ℕ} (μ : (i + k).Partition)
    (hcard : μ.parts.card = i) :
    (excessPartition μ hcard).parts.map (· + 1) + Multiset.replicate (μ.parts.count 1) 1 =
      μ.parts := by
  rw [excessPartition, Nat.Partition.ofSums_parts]
  have hgen : ∀ s : Multiset ℕ, (∀ x ∈ s, 0 < x) →
      ((s.map (· - 1)).filter (· ≠ 0)).map (· + 1) + Multiset.replicate (s.count 1) 1 = s := by
    intro s; induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      intro hs
      have ha : 0 < a := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ x ∈ s, 0 < x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
      by_cases ha1 : a = 1
      · subst ha1; simp only [Multiset.map_cons, Nat.sub_self, Multiset.count_cons_self,
          Multiset.replicate_succ]
        rw [Multiset.filter_cons_of_neg _ (by simp), Multiset.add_cons, ih hs']
      · rw [Multiset.map_cons, Multiset.filter_cons_of_pos _ (by omega), Multiset.map_cons,
          Nat.sub_add_cancel ha, Multiset.count_cons_of_ne (Ne.symm ha1), Multiset.cons_add, ih hs']
  exact hgen μ.parts fun _ hx ↦ μ.parts_pos hx
private lemma sigma_diag_mk_eq {r i₁ i₂ : ℕ} (hi : i₁ = i₂)
    (x₁ : {μ : (i₁ + (r - 1)).Partition // μ.parts.card = i₁})
    (x₂ : {μ : (i₂ + (r - 1)).Partition // μ.parts.card = i₂}) (hp : x₁.1.parts = x₂.1.parts) :
    (⟨i₁, x₁⟩ : Σ i : ℕ, {μ : (i + (r - 1)).Partition // μ.parts.card = i}) = ⟨i₂, x₂⟩ := by
  subst hi; exact congrArg (Sigma.mk i₁) (Subtype.ext (Nat.Partition.ext hp))

/-- Bijection between pairs $(\nu, m) \in \mathrm{Par}(r - 1) \times \mathbb{N}$ and all Young
diagrams $\mu$ occurring on the $r$-th diagonal $j - i = r - 1$. -/
def diagShapeEquiv (r : ℕ) :
    ((r - 1).Partition × ℕ) ≃ Σ i : ℕ, {μ : (i + (r - 1)).Partition // μ.parts.card = i} where
  toFun p := ⟨p.1.parts.card + p.2, ⟨diagShapeFamily p.1 p.2, diagShapeFamily_card_parts p.1 p.2⟩⟩
  invFun s := (excessPartition s.2.1 s.2.2, s.2.1.parts.count 1)
  left_inv p :=
    Prod.ext (excessPartition_diagShapeFamily p.1 p.2) (diagShapeFamily_count_one p.1 p.2)
  right_inv s := by
    rcases s with ⟨i, ⟨μ, hcard⟩⟩
    have hparts := map_succ_excessPartition_add_ones μ hcard
    have hi : (excessPartition μ hcard).parts.card + μ.parts.count 1 = i := by
      simpa [hcard] using congrArg Multiset.card hparts
    exact sigma_diag_mk_eq hi _ _ ((diagShapeFamily_parts _ _).trans hparts)

end PartitionDecompositionAndShapes

section HookComponent

private lemma hasSum_inv_mul_add_one :
    HasSum (fun q : ℕ ↦ (1 : ℝ) / (((q : ℝ) + 1) * ((q : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ ↦ by positivity]
  have htel : ∀ N : ℕ, ∑ q ∈ Finset.range N, (1 : ℝ) / (((q : ℝ) + 1) * ((q : ℝ) + 2)) =
      1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
    have hterm : ∀ q : ℕ, (1 : ℝ) / (((q : ℝ) + 1) * ((q : ℝ) + 2)) =
        1 / ((q : ℝ) + 1) - 1 / (((q + 1 : ℕ) : ℝ) + 1) := fun q ↦ by
      rw [show ((q + 1 : ℕ) : ℝ) + 1 = (q : ℝ) + 2 by push_cast; ring]
      field_simp [show (q : ℝ) + 1 ≠ 0 by positivity, show (q : ℝ) + 2 ≠ 0 by positivity]; ring
    simp_rw [hterm]
    simpa using Finset.sum_range_sub' (fun q : ℕ ↦ (1 : ℝ) / ((q : ℝ) + 1)) N
  simp_rw [htel]
  simpa [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
private lemma summable_inv_pow_mul_pow {a b : ℕ} (hab : 2 ≤ a + b) :
    Summable fun q : ℕ ↦ (1 : ℝ) / (((q : ℝ) + 1) ^ a * ((q : ℝ) + 2) ^ b) := by
  refine summable_inv_add_one_sq.of_nonneg_of_le (fun _ ↦ by positivity) fun q ↦ ?_
  have hq1 : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have hpow : ((q : ℝ) + 1) ^ b ≤ ((q : ℝ) + 2) ^ b :=
    pow_le_pow_left₀ (by positivity) (by linarith) b
  have hden : ((q : ℝ) + 1) ^ 2 ≤ ((q : ℝ) + 1) ^ a * ((q : ℝ) + 2) ^ b :=
    (pow_le_pow_right₀ hq1 hab).trans ((pow_add ((q : ℝ) + 1) a b).le.trans
      (mul_le_mul_of_nonneg_left hpow (by positivity)))
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) hden
private lemma tsum_inv_add_one_pow {k : ℕ} (hk : 2 ≤ k) :
    ∑' q : ℕ, (1 : ℝ) / ((q : ℝ) + 1) ^ k = (riemannZeta (k : ℂ)).re := by
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow
    (by rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < k))
  have hcast : (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (k : ℂ)) =
      (((∑' q : ℕ, (1 : ℝ) / ((q : ℝ) + 1) ^ k : ℝ) : ℂ)) := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun _ ↦ by rw [Complex.cpow_natCast]; push_cast; rfl
  rw [hcast] at hzeta; simpa [Complex.ofReal_re] using (congrArg Complex.re hzeta).symm

/-- Partial-fraction evaluation of $\sum_{q \ge 1} \frac{1}{q^{r-1}(q + 1)}$ for $r \ge 2$. -/
theorem tsum_inv_pow_mul_add_one {r : ℕ} (hr : 2 ≤ r) :
    ∑' q : ℕ, (1 : ℝ) / (((q : ℝ) + 1) ^ (r - 1) * ((q : ℝ) + 2)) =
      (-1 : ℝ) ^ r + ∑ j ∈ Finset.Icc 3 r, (-1 : ℝ) ^ (r + j) * (riemannZeta ((j : ℂ) - 1)).re := by
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 2 := ⟨r - 2, by omega⟩
  clear hr; induction d with
  | zero =>
    rw [show 0 + 2 = 2 by rfl, show 2 - 1 = 1 by rfl, show Finset.Icc 3 2 = ∅ by decide,
      Finset.sum_empty, add_zero]; simp_rw [pow_one]
    exact hasSum_inv_mul_add_one.tsum_eq.trans (by norm_num)
  | succ d ih =>
    rw [show d + 1 + 2 - 1 = d + 2 by omega]; rw [show d + 2 - 1 = d + 1 by omega] at ih
    have hsplit : (fun q : ℕ ↦ (1 : ℝ) / (((q : ℝ) + 1) ^ (d + 2) * ((q : ℝ) + 2))) =
        fun q : ℕ ↦ (1 : ℝ) / ((q : ℝ) + 1) ^ (d + 2) -
          (1 : ℝ) / (((q : ℝ) + 1) ^ (d + 1) * ((q : ℝ) + 2)) := by
      ext q; rw [pow_succ ((q : ℝ) + 1) (d + 1)]
      field_simp [show (q : ℝ) + 1 ≠ 0 by positivity, show (q : ℝ) + 2 ≠ 0 by positivity]; ring
    have hs1 : Summable fun q : ℕ ↦ (1 : ℝ) / ((q : ℝ) + 1) ^ (d + 2) := by
      simpa using summable_inv_pow_mul_pow (a := d + 2) (b := 0) (by omega)
    have hs2 : Summable fun q : ℕ ↦ (1 : ℝ) / (((q : ℝ) + 1) ^ (d + 1) * ((q : ℝ) + 2)) := by
      simpa using summable_inv_pow_mul_pow (a := d + 1) (b := 1) (by omega)
    rw [hsplit, hs1.tsum_sub hs2, tsum_inv_add_one_pow (by omega), ih]
    have hIcc : Finset.Icc 3 (d + 3) = insert (d + 3) (Finset.Icc 3 (d + 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    change (riemannZeta ((d + 2 : ℕ) : ℂ)).re - ((-1 : ℝ) ^ (d + 2) +
        ∑ j ∈ Finset.Icc 3 (d + 2), (-1 : ℝ) ^ (d + 2 + j) * (riemannZeta ((j : ℂ) - 1)).re) =
      (-1 : ℝ) ^ (d + 3) +
        ∑ j ∈ Finset.Icc 3 (d + 3), (-1 : ℝ) ^ (d + 3 + j) * (riemannZeta ((j : ℂ) - 1)).re
    rw [hIcc, Finset.sum_insert (by simp),
      show (-1 : ℝ) ^ (d + 3 + (d + 3)) = 1 by
        rw [show d + 3 + (d + 3) = 2 * (d + 3) by omega, pow_mul]; norm_num,
      one_mul, show (((d + 3 : ℕ) : ℂ) - 1) = ((d + 2 : ℕ) : ℂ) by push_cast; ring,
      show ∑ j ∈ Finset.Icc 3 (d + 2), (-1 : ℝ) ^ (d + 3 + j) * (riemannZeta ((j : ℂ) - 1)).re =
        -∑ j ∈ Finset.Icc 3 (d + 2), (-1 : ℝ) ^ (d + 2 + j) * (riemannZeta ((j : ℂ) - 1)).re by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [show d + 3 + j = (d + 2 + j) + 1 by omega, pow_succ]; ring,
      show (-1 : ℝ) ^ (d + 3) = -((-1 : ℝ) ^ (d + 2)) by rw [pow_succ]; ring]; ring

private lemma C_nu_eq_of_sort_eq {m d : ℕ} (ν : m.Partition) (v : Fin d → ℕ)
    (hsort : ν.parts.sort (· ≥ ·) = List.ofFn v) :
    C_nu ν = ((partMultProd ν : ℝ))⁻¹ *
      ∑' q : {q : Fin d → ℕ // Function.Injective q}, ∏ i : Fin d, a_coeff (v i) (q.1 i + 1) := by
  rw [C_nu_def]; dsimp only
  let l := ν.parts.sort (· ≥ ·)
  have hlen : l.length = d := by rw [show l = List.ofFn v from hsort, List.length_ofFn]
  let e : {q : Fin d → ℕ // Function.Injective q} ≃
      {q : Fin l.length → ℕ // Function.Injective q} :=
    { toFun := fun q ↦ ⟨q.1 ∘ Fin.cast hlen, q.2.comp (finCongr hlen).injective⟩
      invFun := fun q ↦ ⟨q.1 ∘ Fin.cast hlen.symm, q.2.comp (finCongr hlen.symm).injective⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  congr 1; rw [← e.tsum_eq]; refine tsum_congr fun q ↦ ?_
  rw [← (finCongr hlen).symm.prod_comp]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hget : l[(finCongr hlen).symm i] = v i := by
    change l[i.1]'(by omega) = v i; simp [l, hsort]
  rw [hget]; rfl

/-- Segovia's hook formula: for every $r \ge 2$, $C_{(r-1)} = \rho_r$. -/
theorem C_nu_indiscrete {r : ℕ} (hr : 2 ≤ r) :
    C_nu (Nat.Partition.indiscrete (r - 1)) = rho_hook r := by
  have hp : (Nat.Partition.indiscrete (r - 1)).parts = {r - 1} :=
    Nat.Partition.indiscrete_parts (by omega)
  have hmult : partMultProd (Nat.Partition.indiscrete (r - 1)) = 1 := by
    rw [partMultProd_def, hp]; simp
  have hsort : (Nat.Partition.indiscrete (r - 1)).parts.sort (· ≥ ·) =
      List.ofFn (fun _ : Fin 1 ↦ r - 1) := by rw [hp, Multiset.sort_singleton]; rfl
  rw [C_nu_eq_of_sort_eq _ _ hsort, hmult, Nat.cast_one, inv_one, one_mul, rho_hook_def]
  let e : ℕ ≃ {q : Fin 1 → ℕ // Function.Injective q} :=
    { toFun := fun n ↦ ⟨fun _ : Fin 1 ↦ n, fun i j _ ↦ Subsingleton.elim i j⟩
      invFun := fun q ↦ q.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ Subtype.ext (funext fun i ↦ congrArg q.1 (Subsingleton.elim 0 i)) }
  rw [← e.tsum_eq]
  have hterm : (fun n : ℕ ↦ ∏ i : Fin 1, a_coeff (r - 1) ((e n).1 i + 1)) =
      fun n : ℕ ↦ (r.factorial : ℝ)⁻¹ *
        ((1 : ℝ) / (((n : ℝ) + 1) ^ (r - 1) * ((n : ℝ) + 2))) := by
    ext n; rw [Fin.prod_univ_one, show (e n).1 0 = n from rfl, a_coeff_def,
      show r - 1 + 1 = r by omega, show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; rfl,
      show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    field_simp [show (r.factorial : ℝ) ≠ 0 by positivity,
      show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 2 ≠ 0 by positivity]
  rw [hterm, tsum_mul_left, tsum_inv_pow_mul_add_one hr]

private lemma eq_indiscrete_iff_card_parts_lt_two {m : ℕ} (hm : 1 ≤ m) (ν : m.Partition) :
    ν = Nat.Partition.indiscrete m ↔ ¬ 2 ≤ ν.parts.card := by
  have hm0 : m ≠ 0 := by omega
  refine ⟨by rintro rfl; rw [Nat.Partition.indiscrete_parts hm0, Multiset.card_singleton]; omega,
    fun hlt ↦ ?_⟩
  have hne0 : ν.parts.card ≠ 0 := fun h0 ↦ by
    have hs := ν.parts_sum; rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hs; omega
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (by omega : ν.parts.card = 1)
  have hsum := ν.parts_sum; rw [ha, Multiset.sum_singleton] at hsum; subst hsum
  exact Nat.Partition.ext (ha.trans (Nat.Partition.indiscrete_parts hm0).symm)

/-- Non-hook correction: $C_r - \rho_r = \sum_{\nu \vdash r-1,\, \ell(\nu) \ge 2} C_\nu$. -/
theorem C_const_sub_rho_hook {r : ℕ} (hr : 2 ≤ r) :
    C_const r - rho_hook r =
      ∑ ν ∈ Finset.univ.filter (fun ν : (r - 1).Partition ↦ 2 ≤ ν.parts.card), C_nu ν := by
  rw [C_const_eq_sum_C_nu hr, ← C_nu_indiscrete hr]
  have huniv : (Finset.univ : Finset (r - 1).Partition) =
      insert (Nat.Partition.indiscrete (r - 1))
        (Finset.univ.filter fun ν : (r - 1).Partition ↦ 2 ≤ ν.parts.card) := by
    ext ν; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and]
    by_cases h2 : 2 ≤ ν.parts.card
    · exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ trivial⟩
    · exact ⟨fun _ ↦ Or.inl ((eq_indiscrete_iff_card_parts_lt_two (by omega) ν).mpr h2),
        fun _ ↦ trivial⟩
  have hnotMem : Nat.Partition.indiscrete (r - 1) ∉
      Finset.univ.filter (fun ν : (r - 1).Partition ↦ 2 ≤ ν.parts.card) := by
    rw [Finset.mem_filter]
    exact fun h ↦ (eq_indiscrete_iff_card_parts_lt_two (by omega) _).mp rfl h.2
  have hsum : (∑ ν : (r - 1).Partition, C_nu ν) = C_nu (Nat.Partition.indiscrete (r - 1)) +
      ∑ ν ∈ Finset.univ.filter (fun ν : (r - 1).Partition ↦ 2 ≤ ν.parts.card), C_nu ν := by
    conv_lhs => rw [huniv]
    exact Finset.sum_insert hnotMem
  linarith

/-- For every $r \ge 3$, the non-hook correction is strictly positive: $\rho_r < C_r$. -/
theorem rho_hook_lt_C_const {r : ℕ} (hr : 3 ≤ r) : rho_hook r < C_const r := by
  have hsub := C_const_sub_rho_hook (by omega : 2 ≤ r)
  have hmem : TauCeti.Nat.Partition.ones (r - 1) ∈
      Finset.univ.filter (fun ν : (r - 1).Partition ↦ 2 ≤ ν.parts.card) := by
    rw [Finset.mem_filter, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
    exact ⟨Finset.mem_univ _, by omega⟩
  linarith [lt_of_lt_of_le (C_nu_pos (TauCeti.Nat.Partition.ones (r - 1)))
    (Finset.single_le_sum (fun ν _ ↦ (C_nu_pos ν).le) hmem)]

end HookComponent

section ExactDiagonalEvaluations
private lemma riemannZeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  rw [riemannZeta_two, show ((Real.pi : ℂ) ^ 2 / 6) = (((Real.pi ^ 2 / 6 : ℝ) : ℂ))
    by push_cast; rfl, Complex.ofReal_re]
private lemma riemannZeta_four_re : (riemannZeta 4).re = Real.pi ^ 4 / 90 := by
  rw [riemannZeta_four, show ((Real.pi : ℂ) ^ 4 / 90) = (((Real.pi ^ 4 / 90 : ℝ) : ℂ))
    by push_cast; rfl, Complex.ofReal_re]
private lemma tsum_injective_snoc {d : ℕ} (F : Fin d → ℕ → ℝ) (h : ℕ → ℝ)
    (hF_nn : ∀ i n, 0 ≤ F i n) (hh_nn : ∀ n, 0 ≤ h n)
    (hF_sum : ∀ i, Summable (F i)) (hh_sum : Summable h) :
    (∑' q : {q : Fin (d + 1) → ℕ // Function.Injective q},
        (∏ i : Fin d, F i (q.1 i.castSucc)) * h (q.1 (Fin.last d))) =
      (∑' q' : {q' : Fin d → ℕ // Function.Injective q'}, ∏ i : Fin d, F i (q'.1 i)) *
          (∑' x : ℕ, h x) -
        ∑ j : Fin d, ∑' q' : {q' : Fin d → ℕ // Function.Injective q'},
          (∏ i : Fin d, F i (q'.1 i)) * h (q'.1 j) := by
  let Id := {q' : Fin d → ℕ // Function.Injective q'}
  let W : Id × ℕ → ℝ := fun p ↦ (∏ i : Fin d, F i (p.1.1 i)) * h p.2
  have hW_nn : ∀ p : Id × ℕ, 0 ≤ W p := fun _ ↦
    mul_nonneg (Finset.prod_nonneg fun i _ ↦ hF_nn i _) (hh_nn _)
  have hId_sum : Summable fun q' : Id ↦ ∏ i : Fin d, F i (q'.1 i) := by
    have hc : ∀ i : Fin d, Summable fun n : ℕ ↦ ‖(F i n : ℂ)‖ := fun i ↦
      (hF_sum i).congr fun n ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hF_nn i n)]
    exact ((summable_norm_finProd hc).congr fun _ ↦ by
      rw [← Complex.ofReal_prod, Complex.norm_real,
        Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hF_nn i _)]).comp_injective
      Subtype.val_injective
  have hW_sum : Summable W :=
    hId_sum.mul_of_nonneg hh_sum (fun _ ↦ Finset.prod_nonneg fun i _ ↦ hF_nn i _) hh_nn
  let S : Set (Id × ℕ) := {p | ∀ i : Fin d, p.2 ≠ p.1.1 i}
  have hS_sum : Summable (S.indicator W) := hW_sum.of_nonneg_of_le
    (fun p ↦ Set.indicator_nonneg (fun _ _ ↦ hW_nn _) p)
    (fun p ↦ Set.indicator_le_self' (fun _ _ ↦ hW_nn _) p)
  have hSc_sum : Summable (Sᶜ.indicator W) := hW_sum.of_nonneg_of_le
    (fun p ↦ Set.indicator_nonneg (fun _ _ ↦ hW_nn _) p)
    (fun p ↦ Set.indicator_le_self' (fun _ _ ↦ hW_nn _) p)
  have hsplit : ∑' p : Id × ℕ, W p = (∑' p : S, W p.1) + (∑' p : ↑(Sᶜ), W p.1) := by
    rw [tsum_subtype S W, tsum_subtype Sᶜ W, ← hS_sum.tsum_add hSc_sum]
    exact tsum_congr fun p ↦ congrFun (Set.indicator_self_add_compl S W).symm p
  have hprod_eq : ∑' p : Id × ℕ, W p =
      (∑' q' : Id, ∏ i : Fin d, F i (q'.1 i)) * (∑' x : ℕ, h x) := by
    rw [hW_sum.tsum_prod]; simp_rw [W, tsum_mul_left, ← tsum_mul_right]
  let e1 : {q : Fin (d + 1) → ℕ // Function.Injective q} ≃ S :=
    { toFun := fun q ↦ ⟨(⟨fun i ↦ q.1 i.castSucc, fun _ _ hij ↦ Fin.castSucc_inj.mp (q.2 hij)⟩,
        q.1 (Fin.last d)), fun i hi ↦ (Fin.castSucc_ne_last i).symm (q.2 hi)⟩
      invFun := fun p ↦ ⟨Fin.snoc p.1.1.1 p.1.2, fun a b ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b <;>
          intro hab
        · rfl
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab (p.2 j)
        · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab; exact absurd hab.symm (p.2 i)
        · simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (p.1.1.2 hab)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun a ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) a)
      right_inv := fun _ ↦ Subtype.ext (Prod.ext (Subtype.ext (funext fun _ ↦ by simp)) (by simp)) }
  have he1 : ∑' p : S, W p.1 = ∑' q : {q : Fin (d + 1) → ℕ // Function.Injective q},
      (∏ i : Fin d, F i (q.1 i.castSucc)) * h (q.1 (Fin.last d)) :=
    (e1.tsum_eq fun p ↦ W p.1).symm
  let g2 : Fin d × Id → ↑(Sᶜ) := fun r ↦ ⟨(r.2, r.2.1 r.1), by
    change ¬ ∀ i : Fin d, r.2.1 r.1 ≠ r.2.1 i; push Not; exact ⟨r.1, rfl⟩⟩
  have hg2_bij : Function.Bijective g2 := by
    refine ⟨fun r1 r2 hr ↦ ?_, fun p ↦ ?_⟩
    · have hp : (r1.2, r1.2.1 r1.1) = (r2.2, r2.2.1 r2.1) := congrArg Subtype.val hr
      have hq : r1.2 = r2.2 := (Prod.mk.inj hp).1
      have hx : r1.2.1 r1.1 = r2.2.1 r2.1 := (Prod.mk.inj hp).2
      rw [hq] at hx; exact Prod.ext (r2.2.2 hx) hq
    · have hp : ¬ ∀ i : Fin d, p.1.2 ≠ p.1.1.1 i := p.2
      push Not at hp; rcases hp with ⟨j, hj⟩
      exact ⟨(j, p.1.1), Subtype.ext (Prod.ext rfl hj.symm)⟩
  let e2 : Fin d × Id ≃ ↑(Sᶜ) := Equiv.ofBijective g2 hg2_bij
  have he2 : ∑' p : ↑(Sᶜ), W p.1 =
      ∑ j : Fin d, ∑' q' : Id, (∏ i : Fin d, F i (q'.1 i)) * h (q'.1 j) := by
    rw [← e2.tsum_eq fun p ↦ W p.1]
    have hsum_r : Summable fun r : Fin d × Id ↦ W (e2 r).1 :=
      hW_sum.comp_injective (Subtype.val_injective.comp e2.injective)
    rw [hsum_r.tsum_prod, tsum_fintype]; simp only [e2, Equiv.ofBijective_apply, g2, W]
  linarith [hsplit, hprod_eq, he1, he2]
private lemma summable_mul_pointwise {f g : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hg_nn : ∀ n, 0 ≤ g n) (hf : Summable f) (hg : Summable g) : Summable fun n ↦ f n * g n :=
  (hf.mul_of_nonneg hg hf_nn hg_nn).comp_injective fun _ _ h ↦ (Prod.mk.inj h).1
private lemma tsum_injective_two (f g : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n) (hg_nn : ∀ n, 0 ≤ g n)
    (hf : Summable f) (hg : Summable g) :
    (∑' q : {q : Fin 2 → ℕ // Function.Injective q}, f (q.1 0) * g (q.1 1)) =
      (∑' n : ℕ, f n) * (∑' n : ℕ, g n) - ∑' n : ℕ, f n * g n := by
  have h := tsum_injective_snoc (d := 1) (fun _ ↦ f) g (fun _ ↦ hf_nn) hg_nn (fun _ ↦ hf) hg
  simp_rw [show ∀ q : {q : Fin 2 → ℕ // Function.Injective q},
    (∏ i : Fin 1, f (q.1 i.castSucc)) * g (q.1 (Fin.last 1)) = f (q.1 0) * g (q.1 1)
    from fun _ ↦ by simp] at h
  let e1 : ℕ ≃ {q' : Fin 1 → ℕ // Function.Injective q'} :=
    { toFun := fun n ↦ ⟨fun _ : Fin 1 ↦ n, fun i j _ ↦ Subsingleton.elim i j⟩
      invFun := fun q' ↦ q'.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun q' ↦ Subtype.ext (funext fun i ↦ congrArg q'.1 (Subsingleton.elim 0 i)) }
  rw [h, Fin.sum_univ_one, ← e1.tsum_eq, ← e1.tsum_eq]; simp [e1]
private lemma tsum_injective_three_pair (f g : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n)
    (hg_nn : ∀ n, 0 ≤ g n) (hf : Summable f) (hg : Summable g) :
    (∑' q : {q : Fin 3 → ℕ // Function.Injective q}, f (q.1 0) * g (q.1 1) * g (q.1 2)) =
      (∑' n : ℕ, f n) * (∑' n : ℕ, g n) ^ 2 - 2 * (∑' n : ℕ, g n) * (∑' n : ℕ, f n * g n) -
        (∑' n : ℕ, f n) * (∑' n : ℕ, g n ^ 2) + 2 * ∑' n : ℕ, f n * g n ^ 2 := by
  let F : Fin 2 → ℕ → ℝ := ![f, g]
  have h := tsum_injective_snoc F g (fun i n ↦ by fin_cases i <;> simp [F, hf_nn n, hg_nn n])
    hg_nn (fun i ↦ by fin_cases i <;> simpa [F]) hg
  simp_rw [show ∀ q : {q : Fin 3 → ℕ // Function.Injective q},
      (∏ i : Fin 2, F i (q.1 i.castSucc)) * g (q.1 (Fin.last 2)) =
        f (q.1 0) * g (q.1 1) * g (q.1 2) from fun _ ↦ by rw [Fin.prod_univ_two]; rfl,
    show ∀ q' : {q' : Fin 2 → ℕ // Function.Injective q'},
      ∏ i : Fin 2, F i (q'.1 i) = f (q'.1 0) * g (q'.1 1) from fun _ ↦ Fin.prod_univ_two _] at h
  rw [Fin.sum_univ_two] at h
  have h1 := tsum_injective_two f g hf_nn hg_nn hf hg
  have h2 := tsum_injective_two (fun n ↦ f n * g n) g (fun n ↦ mul_nonneg (hf_nn n) (hg_nn n))
    hg_nn (summable_mul_pointwise hf_nn hg_nn hf hg) hg
  have h3 := tsum_injective_two f (fun n ↦ g n * g n) hf_nn
    (fun n ↦ mul_nonneg (hg_nn n) (hg_nn n)) hf (summable_mul_pointwise hg_nn hg_nn hg hg)
  rw [show (∑' q' : {q' : Fin 2 → ℕ // Function.Injective q'},
        f (q'.1 0) * g (q'.1 1) * g (q'.1 0)) =
        ∑' q', (f (q'.1 0) * g (q'.1 0)) * g (q'.1 1) from tsum_congr fun _ ↦ by ring,
      show (∑' q' : {q' : Fin 2 → ℕ // Function.Injective q'},
        f (q'.1 0) * g (q'.1 1) * g (q'.1 1)) =
        ∑' q', f (q'.1 0) * (g (q'.1 1) * g (q'.1 1)) from tsum_congr fun _ ↦ by ring,
      h1, h2, h3,
      show (∑' n : ℕ, g n * g n) = ∑' n : ℕ, g n ^ 2 from tsum_congr fun _ ↦ by ring,
      show (∑' n : ℕ, f n * g n * g n) = ∑' n : ℕ, f n * g n ^ 2 from tsum_congr fun _ ↦ by ring,
      show (∑' n : ℕ, f n * (g n * g n)) = ∑' n : ℕ, f n * g n ^ 2 from
        tsum_congr fun _ ↦ by ring] at h
  rw [h]; ring
private lemma tsum_injective_perm3 (σ : Equiv.Perm (Fin 3)) (H : (Fin 3 → ℕ) → ℝ) :
    (∑' q' : {q' : Fin 3 → ℕ // Function.Injective q'}, H (q'.1 ∘ σ)) =
      ∑' q' : {q' : Fin 3 → ℕ // Function.Injective q'}, H q'.1 := by
  let es : {q' : Fin 3 → ℕ // Function.Injective q'} ≃
      {q' : Fin 3 → ℕ // Function.Injective q'} :=
    { toFun := fun q' ↦ ⟨q'.1 ∘ σ, q'.2.comp σ.injective⟩
      invFun := fun q' ↦ ⟨q'.1 ∘ σ.symm, q'.2.comp σ.symm.injective⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp) }
  exact es.tsum_eq fun q' ↦ H q'.1
private lemma tsum_injective_four_const (g : ℕ → ℝ) (hg_nn : ∀ n, 0 ≤ g n) (hg : Summable g) :
    (∑' q : {q : Fin 4 → ℕ // Function.Injective q},
        g (q.1 0) * g (q.1 1) * g (q.1 2) * g (q.1 3)) =
      (∑' n : ℕ, g n) ^ 4 - 6 * (∑' n : ℕ, g n) ^ 2 * (∑' n : ℕ, g n ^ 2) +
        8 * (∑' n : ℕ, g n) * (∑' n : ℕ, g n ^ 3) +
        3 * (∑' n : ℕ, g n ^ 2) ^ 2 - 6 * ∑' n : ℕ, g n ^ 4 := by
  have h := tsum_injective_snoc (fun _ : Fin 3 ↦ g) g (fun _ ↦ hg_nn) hg_nn (fun _ ↦ hg) hg
  simp_rw [show ∀ q : {q : Fin 4 → ℕ // Function.Injective q},
      (∏ i : Fin 3, g (q.1 i.castSucc)) * g (q.1 (Fin.last 3)) =
        g (q.1 0) * g (q.1 1) * g (q.1 2) * g (q.1 3) from fun _ ↦ by
        rw [Fin.prod_univ_three]; rfl,
    show ∀ q' : {q' : Fin 3 → ℕ // Function.Injective q'},
      ∏ i : Fin 3, g (q'.1 i) = g (q'.1 0) * g (q'.1 1) * g (q'.1 2)
      from fun _ ↦ Fin.prod_univ_three _] at h
  rw [Fin.sum_univ_three] at h
  let I3 := {q' : Fin 3 → ℕ // Function.Injective q'}
  let H : (Fin 3 → ℕ) → ℝ := fun q ↦ g (q 0) ^ 2 * g (q 1) * g (q 2)
  have hp0 : (∑' q' : I3, g (q'.1 0) * g (q'.1 1) * g (q'.1 2) * g (q'.1 0)) =
      ∑' q' : I3, H q'.1 := tsum_congr fun _ ↦ by dsimp [H]; ring
  have hp1 : (∑' q' : I3, g (q'.1 0) * g (q'.1 1) * g (q'.1 2) * g (q'.1 1)) =
      ∑' q' : I3, H q'.1 := (tsum_congr fun q' : I3 ↦ by
      have h0 : (q'.1 ∘ Equiv.swap 0 1) 0 = q'.1 1 := rfl
      have h1 : (q'.1 ∘ Equiv.swap 0 1) 1 = q'.1 0 := rfl
      have h2 : (q'.1 ∘ Equiv.swap 0 1) 2 = q'.1 2 := rfl
      dsimp only [H]; rw [h0, h1, h2]; ring).trans (tsum_injective_perm3 (Equiv.swap 0 1) H)
  have hp2 : (∑' q' : I3, g (q'.1 0) * g (q'.1 1) * g (q'.1 2) * g (q'.1 2)) =
      ∑' q' : I3, H q'.1 := (tsum_congr fun q' : I3 ↦ by
      have h0 : (q'.1 ∘ Equiv.swap 0 2) 0 = q'.1 2 := rfl
      have h1 : (q'.1 ∘ Equiv.swap 0 2) 1 = q'.1 1 := rfl
      have h2 : (q'.1 ∘ Equiv.swap 0 2) 2 = q'.1 0 := rfl
      dsimp only [H]; rw [h0, h1, h2]; ring).trans (tsum_injective_perm3 (Equiv.swap 0 2) H)
  have hg2_sum : Summable (fun n ↦ g n ^ 2) :=
    (summable_mul_pointwise hg_nn hg_nn hg hg).congr fun n ↦ (sq (g n)).symm
  rw [hp0, hp1, hp2, tsum_injective_three_pair g g hg_nn hg_nn hg hg] at h
  dsimp only [I3, H] at h
  rw [tsum_injective_three_pair (fun n ↦ g n ^ 2) g (fun _ ↦ sq_nonneg _) hg_nn hg2_sum hg,
    show (∑' n : ℕ, g n * g n) = ∑' n : ℕ, g n ^ 2 from tsum_congr fun _ ↦ by ring,
    show (∑' n : ℕ, g n * g n ^ 2) = ∑' n : ℕ, g n ^ 3 from tsum_congr fun _ ↦ by ring,
    show (∑' n : ℕ, g n ^ 2 * g n) = ∑' n : ℕ, g n ^ 3 from tsum_congr fun _ ↦ by ring,
    show (∑' n : ℕ, g n ^ 2 * g n ^ 2) = ∑' n : ℕ, g n ^ 4 from tsum_congr fun _ ↦ by ring] at h
  rw [h]; ring
private noncomputable def S_pf (a b : ℕ) : ℝ :=
  ∑' q : ℕ, (1 : ℝ) / (((q : ℝ) + 1) ^ a * ((q : ℝ) + 2) ^ b)
private lemma S_pf_one_right {a : ℕ} (ha : 1 ≤ a) :
    S_pf a 1 = (-1 : ℝ) ^ (a + 1) +
      ∑ j ∈ Finset.Icc 3 (a + 1), (-1 : ℝ) ^ (a + 1 + j) * (riemannZeta ((j : ℂ) - 1)).re := by
  simpa [S_pf] using tsum_inv_pow_mul_add_one (r := a + 1) (by omega)
private lemma tsum_inv_add_two_pow {b : ℕ} (hb : 2 ≤ b) :
    ∑' q : ℕ, (1 : ℝ) / ((q : ℝ) + 2) ^ b = (riemannZeta (b : ℂ)).re - 1 := by
  have hs : Summable fun q : ℕ ↦ (1 : ℝ) / ((q : ℝ) + 1) ^ b := by
    simpa using summable_inv_pow_mul_pow (a := b) (b := 0) (by omega)
  have hshift := hs.tsum_eq_zero_add
  have htail : (∑' q : ℕ, (1 : ℝ) / (((q + 1 : ℕ) : ℝ) + 1) ^ b) =
      ∑' q : ℕ, (1 : ℝ) / ((q : ℝ) + 2) ^ b := tsum_congr fun _ ↦ by congr 2; push_cast; ring
  rw [tsum_inv_add_one_pow hb, show (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ b = 1 by simp, htail] at hshift
  linarith
private lemma S_pf_one_left_succ {b : ℕ} (hb : 1 ≤ b) :
    S_pf 1 (b + 1) = S_pf 1 b - ((riemannZeta ((b + 1 : ℕ) : ℂ)).re - 1) := by
  dsimp only [S_pf]
  have hsplit : (fun q : ℕ ↦ (1 : ℝ) / (((q : ℝ) + 1) ^ 1 * ((q : ℝ) + 2) ^ (b + 1))) =
      fun q : ℕ ↦ (1 : ℝ) / (((q : ℝ) + 1) ^ 1 * ((q : ℝ) + 2) ^ b) -
        (1 : ℝ) / ((q : ℝ) + 2) ^ (b + 1) := by
    ext q; rw [pow_one, pow_succ ((q : ℝ) + 2) b]
    field_simp [show (q : ℝ) + 1 ≠ 0 by positivity, show (q : ℝ) + 2 ≠ 0 by positivity]; ring
  have hs2 : Summable fun q : ℕ ↦ (1 : ℝ) / ((q : ℝ) + 2) ^ (b + 1) := by
    simpa using summable_inv_pow_mul_pow (a := 0) (b := b + 1) (by omega)
  rw [hsplit, (summable_inv_pow_mul_pow (a := 1) (b := b) (by omega)).tsum_sub hs2,
    tsum_inv_add_two_pow (by omega)]
private lemma S_pf_succ_succ {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    S_pf (a + 1) (b + 1) = S_pf (a + 1) b - S_pf a (b + 1) := by
  dsimp only [S_pf]
  have hsplit : (fun q : ℕ ↦ (1 : ℝ) / (((q : ℝ) + 1) ^ (a + 1) * ((q : ℝ) + 2) ^ (b + 1))) =
      fun q : ℕ ↦ (1 : ℝ) / (((q : ℝ) + 1) ^ (a + 1) * ((q : ℝ) + 2) ^ b) -
        (1 : ℝ) / (((q : ℝ) + 1) ^ a * ((q : ℝ) + 2) ^ (b + 1)) := by
    ext q; rw [pow_succ ((q : ℝ) + 1) a, pow_succ ((q : ℝ) + 2) b]
    field_simp [show (q : ℝ) + 1 ≠ 0 by positivity, show (q : ℝ) + 2 ≠ 0 by positivity]; ring
  rw [hsplit, (summable_inv_pow_mul_pow (a := a + 1) (b := b) (by omega)).tsum_sub
    (summable_inv_pow_mul_pow (a := a) (b := b + 1) (by omega))]
private lemma S_pf_1_1 : S_pf 1 1 = 1 := by
  rw [S_pf_one_right le_rfl, show Finset.Icc 3 2 = ∅ by decide]; norm_num
private lemma S_pf_2_1 : S_pf 2 1 = Real.pi ^ 2 / 6 - 1 := by
  rw [S_pf_one_right (by omega), show Finset.Icc 3 3 = {3} by decide, Finset.sum_singleton]
  norm_num [riemannZeta_two_re]; ring
private lemma S_pf_3_1 : S_pf 3 1 = 1 - Real.pi ^ 2 / 6 + (riemannZeta 3).re := by
  rw [S_pf_one_right (by omega), show Finset.Icc 3 4 = {3, 4} by decide,
    Finset.sum_pair (by decide)]; norm_num [riemannZeta_two_re]; ring
private lemma S_pf_4_1 :
    S_pf 4 1 = -1 + Real.pi ^ 2 / 6 - (riemannZeta 3).re + Real.pi ^ 4 / 90 := by
  rw [S_pf_one_right (by omega), show Finset.Icc 3 5 = insert 3 {4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  norm_num [riemannZeta_two_re, riemannZeta_four_re]; ring
private lemma S_pf_1_2 : S_pf 1 2 = 2 - Real.pi ^ 2 / 6 := by
  rw [S_pf_one_left_succ le_rfl, S_pf_1_1]; norm_num [riemannZeta_two_re]; ring
private lemma S_pf_1_3 : S_pf 1 3 = 3 - Real.pi ^ 2 / 6 - (riemannZeta 3).re := by
  rw [S_pf_one_left_succ (by omega), S_pf_1_2]; norm_num; ring
private lemma S_pf_1_4 :
    S_pf 1 4 = 4 - Real.pi ^ 2 / 6 - (riemannZeta 3).re - Real.pi ^ 4 / 90 := by
  rw [S_pf_one_left_succ (by omega), S_pf_1_3]; norm_num [riemannZeta_four_re]; ring
private lemma S_pf_2_2 : S_pf 2 2 = Real.pi ^ 2 / 3 - 3 := by
  rw [S_pf_succ_succ le_rfl le_rfl, S_pf_2_1, S_pf_1_2]; ring
private lemma S_pf_3_2 : S_pf 3 2 = 4 - Real.pi ^ 2 / 2 + (riemannZeta 3).re := by
  rw [S_pf_succ_succ (by omega) le_rfl, S_pf_3_1, S_pf_2_2]; ring
private lemma S_pf_4_2 :
    S_pf 4 2 = -5 + 2 * Real.pi ^ 2 / 3 - 2 * (riemannZeta 3).re + Real.pi ^ 4 / 90 := by
  rw [S_pf_succ_succ (by omega) le_rfl, S_pf_4_1, S_pf_3_2]; ring
private lemma S_pf_2_3 : S_pf 2 3 = -6 + Real.pi ^ 2 / 2 + (riemannZeta 3).re := by
  rw [S_pf_succ_succ le_rfl (by omega), S_pf_2_2, S_pf_1_3]; ring
private lemma S_pf_3_3 : S_pf 3 3 = 10 - Real.pi ^ 2 := by
  rw [S_pf_succ_succ (by omega) (by omega), S_pf_3_2, S_pf_2_3]; ring
private lemma S_pf_4_3 :
    S_pf 4 3 = -15 + 5 * Real.pi ^ 2 / 3 - 2 * (riemannZeta 3).re + Real.pi ^ 4 / 90 := by
  rw [S_pf_succ_succ (by omega) (by omega), S_pf_4_2, S_pf_3_3]; ring
private lemma S_pf_2_4 :
    S_pf 2 4 = -10 + 2 * Real.pi ^ 2 / 3 + 2 * (riemannZeta 3).re + Real.pi ^ 4 / 90 := by
  rw [S_pf_succ_succ le_rfl (by omega), S_pf_2_3, S_pf_1_4]; ring
private lemma S_pf_3_4 :
    S_pf 3 4 = 20 - 5 * Real.pi ^ 2 / 3 - 2 * (riemannZeta 3).re - Real.pi ^ 4 / 90 := by
  rw [S_pf_succ_succ (by omega) (by omega), S_pf_3_3, S_pf_2_4]; ring
private lemma S_pf_4_4 : S_pf 4 4 = -35 + 10 * Real.pi ^ 2 / 3 + Real.pi ^ 4 / 45 := by
  rw [S_pf_succ_succ (by omega) (by omega), S_pf_4_3, S_pf_3_4]; ring
private lemma tsum_a_coeff_eq (k : ℕ) :
    (∑' q : ℕ, a_coeff k (q + 1)) = (((k + 1).factorial : ℝ))⁻¹ * S_pf k 1 := by
  dsimp only [S_pf]; rw [← tsum_mul_left]; refine tsum_congr fun q ↦ ?_
  rw [a_coeff_def, show ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 by push_cast; rfl,
    show (q : ℝ) + 1 + 1 = (q : ℝ) + 2 by ring, pow_one]
  field_simp [show ((k + 1).factorial : ℝ) ≠ 0 by positivity,
    show (q : ℝ) + 1 ≠ 0 by positivity, show (q : ℝ) + 2 ≠ 0 by positivity]
private lemma tsum_a_coeff_mul_eq (k₁ k₂ : ℕ) :
    (∑' q : ℕ, a_coeff k₁ (q + 1) * a_coeff k₂ (q + 1)) =
      (((k₁ + 1).factorial : ℝ) * ((k₂ + 1).factorial : ℝ))⁻¹ * S_pf (k₁ + k₂) 2 := by
  dsimp only [S_pf]; rw [← tsum_mul_left]; refine tsum_congr fun q ↦ ?_
  rw [a_coeff_def, a_coeff_def, show ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 by push_cast; rfl,
    show (q : ℝ) + 1 + 1 = (q : ℝ) + 2 by ring, pow_add]
  field_simp [show ((k₁ + 1).factorial : ℝ) ≠ 0 by positivity,
    show ((k₂ + 1).factorial : ℝ) ≠ 0 by positivity,
    show (q : ℝ) + 1 ≠ 0 by positivity, show (q : ℝ) + 2 ≠ 0 by positivity]
private lemma tsum_a_coeff_pow_eq (k p : ℕ) : (∑' q : ℕ, a_coeff k (q + 1) ^ p) =
    (((k + 1).factorial : ℝ) ^ p)⁻¹ * S_pf (k * p) p := by
  dsimp only [S_pf]; rw [← tsum_mul_left]; refine tsum_congr fun q ↦ ?_
  rw [a_coeff_def, show ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 by push_cast; rfl,
    show (q : ℝ) + 1 + 1 = (q : ℝ) + 2 by ring, div_pow, one_pow, mul_pow, mul_pow, ← pow_mul]
  field_simp [show ((k + 1).factorial : ℝ) ≠ 0 by positivity,
    show (q : ℝ) + 1 ≠ 0 by positivity, show (q : ℝ) + 2 ≠ 0 by positivity]
private lemma tsum_a_coeff_mul_sq_eq (k₁ k₂ : ℕ) :
    (∑' q : ℕ, a_coeff k₁ (q + 1) * a_coeff k₂ (q + 1) ^ 2) =
      (((k₁ + 1).factorial : ℝ) * ((k₂ + 1).factorial : ℝ) ^ 2)⁻¹ * S_pf (k₁ + 2 * k₂) 3 := by
  dsimp only [S_pf]; rw [← tsum_mul_left]; refine tsum_congr fun q ↦ ?_
  rw [a_coeff_def, a_coeff_def, show ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 by push_cast; rfl,
    show (q : ℝ) + 1 + 1 = (q : ℝ) + 2 by ring, pow_add, mul_comm 2 k₂,
    pow_mul ((q : ℝ) + 1) k₂ 2]
  field_simp [show ((k₁ + 1).factorial : ℝ) ≠ 0 by positivity,
    show ((k₂ + 1).factorial : ℝ) ≠ 0 by positivity,
    show (q : ℝ) + 1 ≠ 0 by positivity, show (q : ℝ) + 2 ≠ 0 by positivity]
private lemma partMultProd_ones {m : ℕ} (hm : 1 ≤ m) :
    partMultProd (TauCeti.Nat.Partition.ones m) = m.factorial := by
  rw [partMultProd_def, TauCeti.Nat.Partition.ones_parts,
    show (Multiset.replicate m 1).toFinset = {1} by ext; simp [Nat.ne_of_gt hm],
    Finset.prod_singleton, Multiset.count_replicate_self]
private lemma sort_parts_ones (m : ℕ) :
    (TauCeti.Nat.Partition.ones m).parts.sort (· ≥ ·) = List.replicate m 1 := by
  rw [TauCeti.Nat.Partition.ones_parts]; induction m with
  | zero => simp
  | succ m ih => rw [Multiset.replicate_succ, Multiset.sort_cons _ _ _ fun b hb ↦ by
      rw [Multiset.mem_replicate] at hb; omega, ih, List.replicate_succ]
private lemma C_nu_of_sort_two {m : ℕ} (ν : m.Partition) {a b : ℕ}
    (hsort : ν.parts.sort (· ≥ ·) = [a, b]) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    C_nu ν = ((partMultProd ν : ℝ))⁻¹ * ((∑' q : ℕ, a_coeff a (q + 1)) *
      (∑' q : ℕ, a_coeff b (q + 1)) - ∑' q : ℕ, a_coeff a (q + 1) * a_coeff b (q + 1)) := by
  rw [C_nu_eq_of_sort_eq ν ![a, b] hsort]; congr 1; simp_rw [Fin.prod_univ_two]
  exact tsum_injective_two _ _ (fun _ ↦ (a_coeff_pos (by omega)).le)
    (fun _ ↦ (a_coeff_pos (by omega)).le) (summable_a_coeff ha) (summable_a_coeff hb)
private lemma C_nu_of_sort_three_pair {m : ℕ} (ν : m.Partition) {a b : ℕ}
    (hsort : ν.parts.sort (· ≥ ·) = [a, b, b]) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    C_nu ν = ((partMultProd ν : ℝ))⁻¹ *
      ((∑' q : ℕ, a_coeff a (q + 1)) * (∑' q : ℕ, a_coeff b (q + 1)) ^ 2 -
        2 * (∑' q : ℕ, a_coeff b (q + 1)) * (∑' q : ℕ, a_coeff a (q + 1) * a_coeff b (q + 1)) -
        (∑' q : ℕ, a_coeff a (q + 1)) * (∑' q : ℕ, a_coeff b (q + 1) ^ 2) +
        2 * ∑' q : ℕ, a_coeff a (q + 1) * a_coeff b (q + 1) ^ 2) := by
  rw [C_nu_eq_of_sort_eq ν ![a, b, b] hsort]; congr 1; simp_rw [Fin.prod_univ_three]
  exact tsum_injective_three_pair _ _ (fun _ ↦ (a_coeff_pos (by omega)).le)
    (fun _ ↦ (a_coeff_pos (by omega)).le) (summable_a_coeff ha) (summable_a_coeff hb)
private lemma sum_C_nu_of_sort_list {m : ℕ} (L : List m.Partition)
    (hnodup : (L.map fun ν : m.Partition ↦ ν.parts.sort (· ≥ ·)).Nodup)
    (huniv : ∀ ν : m.Partition, ν.parts.sort (· ≥ ·) ∈
      L.map fun p : m.Partition ↦ p.parts.sort (· ≥ ·)) :
    (∑ ν : m.Partition, C_nu ν) = (L.map C_nu).sum := by
  have htf : L.toFinset = (Finset.univ : Finset m.Partition) := by
    ext ν; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    rcases List.mem_map.mp (huniv ν) with ⟨p, hp, hsort⟩
    exact Nat.Partition.sort_parts_injective hsort.symm ▸ hp
  rw [← htf, List.sum_toFinset _ (List.Nodup.of_map _ hnodup)]
private lemma sorted_pos_sum_two {l : List ℕ} (hsum : l.sum = 2) (hpos : ∀ x ∈ l, 1 ≤ x) :
    l ∈ ([[2], [1, 1]] : List (List ℕ)) := by
  have hlen : l.length ≤ 2 := hsum ▸ List.length_le_sum_of_one_le l hpos
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hsum
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; simp
  · have ha := hpos a (by simp); have hb := hpos b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    (obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega); simp
  · simp only [List.length_cons] at hlen; omega
private lemma sorted_pos_sum_three {l : List ℕ} (hsum : l.sum = 3) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hpw : l.Pairwise (· ≥ ·)) : l ∈ ([[3], [2, 1], [1, 1, 1]] : List (List ℕ)) := by
  have hlen : l.length ≤ 3 := hsum ▸ List.length_le_sum_of_one_le l hpos
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · simp at hsum
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; simp
  · have ha := hpos a (by simp); have hb := hpos b (by simp)
    have hab : b ≤ a := (List.pairwise_cons.mp hpw).1 b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    (obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 1 := by omega); simp
  · have ha := hpos a (by simp); have hb := hpos b (by simp); have hc := hpos c (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    (obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 := by omega); simp
  · simp only [List.length_cons] at hlen; omega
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

/-- Exact evaluation of Segovia's hook constant $\rho_2 = 1/2$. -/
@[simp] theorem rho_hook_two : rho_hook 2 = 1 / 2 := by
  rw [rho_hook_def, show Finset.Icc 3 2 = ∅ by decide]; norm_num

/-- Exact evaluation of $C_{(1)} = 1/2$. -/
@[simp] theorem C_nu_indiscrete_one : C_nu (Nat.Partition.indiscrete 1) = 1 / 2 := by
  simpa using (C_nu_indiscrete (r := 2) le_rfl).trans rho_hook_two

/-- Exact evaluation of the second diagonal constant $C_2 = 1/2$. -/
@[simp] theorem C_const_two : C_const 2 = 1 / 2 := by
  rw [C_const_eq_sum_C_nu le_rfl]; change ∑ ν : (1 : ℕ).Partition, C_nu ν = 1 / 2
  rw [Finset.univ_unique, Finset.sum_singleton,
    show (default : (1 : ℕ).Partition) = Nat.Partition.indiscrete 1 from Subsingleton.elim _ _,
    C_nu_indiscrete_one]

/-- Exact evaluation of Segovia's hook constant $\rho_3 = (\zeta(2) - 1)/6$. -/
theorem rho_hook_three_zeta : rho_hook 3 = ((riemannZeta 2).re - 1) / 6 := by
  rw [rho_hook_def, show Finset.Icc 3 3 = {3} by decide, Finset.sum_singleton]; norm_num; ring

/-- Exact evaluation of Segovia's hook constant $\rho_3 = \pi^2 / 36 - 1/6$. -/
theorem rho_hook_three : rho_hook 3 = Real.pi ^ 2 / 36 - 1 / 6 := by
  rw [rho_hook_three_zeta, riemannZeta_two_re]; ring

/-- Exact evaluation of the hook contribution $C_{(2)} = (\zeta(2) - 1)/6$ at $r = 3$. -/
theorem C_nu_indiscrete_two_zeta :
    C_nu (Nat.Partition.indiscrete 2) = ((riemannZeta 2).re - 1) / 6 :=
  (C_nu_indiscrete (r := 3) (by omega)).trans rho_hook_three_zeta

/-- Exact evaluation of the hook contribution $C_{(2)} = \pi^2 / 36 - 1/6$ at $r = 3$. -/
theorem C_nu_indiscrete_two : C_nu (Nat.Partition.indiscrete 2) = Real.pi ^ 2 / 36 - 1 / 6 :=
  (C_nu_indiscrete (r := 3) (by omega)).trans rho_hook_three

/-- Exact evaluation of the non-hook piece $C_{(1,1)} = 1/2 - \pi^2 / 24$ at $r = 3$. -/
theorem C_nu_ones_two : C_nu (TauCeti.Nat.Partition.ones 2) = 1 / 2 - Real.pi ^ 2 / 24 := by
  rw [C_nu_of_sort_two _ (sort_parts_ones 2) le_rfl le_rfl, partMultProd_ones (by omega),
    tsum_a_coeff_eq 1, tsum_a_coeff_mul_eq 1 1, S_pf_1_1, S_pf_2_2]; norm_num; ring

/-- Exact evaluation of the third diagonal constant $C_3 = 1/3 - \pi^2 / 72$. -/
theorem C_const_three : C_const 3 = 1 / 3 - Real.pi ^ 2 / 72 := by
  rw [C_const_eq_sum_C_nu (by omega), show (3 - 1 : ℕ) = 2 by rfl]
  let L : List (2 : ℕ).Partition := [Nat.Partition.indiscrete 2, TauCeti.Nat.Partition.ones 2]
  have hmap : L.map (fun p ↦ p.parts.sort (· ≥ ·)) = [[2], [1, 1]] := by
    simp only [L, List.map, Nat.Partition.indiscrete_parts (by decide : (2 : ℕ) ≠ 0),
      Multiset.sort_singleton, sort_parts_ones]; rfl
  rw [sum_C_nu_of_sort_list L (by rw [hmap]; decide) fun ν ↦ hmap ▸
    sorted_pos_sum_two (Nat.Partition.sum_sort_parts ν)
      fun x hx ↦ ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)]
  simp only [L, List.map, List.sum_cons, List.sum_nil, add_zero, C_nu_indiscrete_two,
    C_nu_ones_two]; ring

/-- Exact evaluation of Segovia's hook constant $\rho_4 = 1/24 - \pi^2 / 144 + \zeta(3) / 24$. -/
theorem rho_hook_four : rho_hook 4 = 1 / 24 - Real.pi ^ 2 / 144 + (riemannZeta 3).re / 24 := by
  rw [rho_hook_def, show Finset.Icc 3 4 = {3, 4} by decide, Finset.sum_pair (by decide)]
  norm_num [riemannZeta_two_re]; ring

/-- Exact evaluation of the hook contribution $C_{(3)}$ at $r = 4$. -/
theorem C_nu_indiscrete_three :
    C_nu (Nat.Partition.indiscrete 3) = 1 / 24 - Real.pi ^ 2 / 144 + (riemannZeta 3).re / 24 :=
  (C_nu_indiscrete (r := 4) (by omega)).trans rho_hook_four

/-- Exact evaluation of the non-hook contribution $C_{(2,1)}$ at $r = 4$. -/
theorem C_nu_two_one : C_nu (TauCeti.Nat.Partition.singletonSecondRow 1) =
    -5 / 12 + Real.pi ^ 2 / 18 - (riemannZeta 3).re / 12 := by
  have hmult : partMultProd (TauCeti.Nat.Partition.singletonSecondRow 1) = 1 := by
    rw [partMultProd_def, TauCeti.Nat.Partition.singletonSecondRow_parts,
      show ({2, 1} : Multiset ℕ).toFinset = {2, 1} from rfl, Finset.prod_pair (by decide)]; decide
  rw [C_nu_of_sort_two _ (TauCeti.Nat.Partition.sort_parts_singletonSecondRow 1)
    (by omega) le_rfl, hmult, tsum_a_coeff_eq 2, tsum_a_coeff_eq 1, tsum_a_coeff_mul_eq 2 1,
    S_pf_2_1, S_pf_1_1, S_pf_3_2]; norm_num; ring

/-- Exact evaluation of the non-hook contribution $C_{(1,1,1)} = 5/8 - \pi^2 / 16$ at $r = 4$. -/
theorem C_nu_ones_three : C_nu (TauCeti.Nat.Partition.ones 3) = 5 / 8 - Real.pi ^ 2 / 16 := by
  rw [C_nu_of_sort_three_pair (TauCeti.Nat.Partition.ones 3) (sort_parts_ones 3) le_rfl le_rfl,
    partMultProd_ones (by omega),
    show (∑' q : ℕ, a_coeff 1 (q + 1) * a_coeff 1 (q + 1)) = ∑' q : ℕ, a_coeff 1 (q + 1) ^ 2
      from tsum_congr fun _ ↦ by ring,
    show (∑' q : ℕ, a_coeff 1 (q + 1) * a_coeff 1 (q + 1) ^ 2) = ∑' q : ℕ, a_coeff 1 (q + 1) ^ 3
      from tsum_congr fun _ ↦ by ring,
    tsum_a_coeff_eq 1, tsum_a_coeff_pow_eq 1 2, tsum_a_coeff_pow_eq 1 3,
    S_pf_1_1, S_pf_2_2, S_pf_3_3]; norm_num; ring

/-- Exact evaluation of the fourth diagonal constant $C_4 = 1/4 - \pi^2 / 72 - \zeta(3) / 24$. -/
theorem C_const_four : C_const 4 = 1 / 4 - Real.pi ^ 2 / 72 - (riemannZeta 3).re / 24 := by
  rw [C_const_eq_sum_C_nu (by omega), show (4 - 1 : ℕ) = 3 by rfl]
  let L : List (3 : ℕ).Partition := [Nat.Partition.indiscrete 3,
    TauCeti.Nat.Partition.singletonSecondRow 1, TauCeti.Nat.Partition.ones 3]
  have hmap : L.map (fun p ↦ p.parts.sort (· ≥ ·)) = [[3], [2, 1], [1, 1, 1]] := by
    simp only [L, List.map, Nat.Partition.indiscrete_parts (by decide : (3 : ℕ) ≠ 0),
      Multiset.sort_singleton, TauCeti.Nat.Partition.sort_parts_singletonSecondRow,
      sort_parts_ones]; rfl
  rw [sum_C_nu_of_sort_list L (by rw [hmap]; decide) fun ν ↦ hmap ▸
    sorted_pos_sum_three (Nat.Partition.sum_sort_parts ν)
      (fun x hx ↦ ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx))
      (Multiset.pairwise_sort ν.parts (· ≥ ·))]
  simp only [L, List.map, List.sum_cons, List.sum_nil, add_zero, C_nu_indiscrete_three,
    C_nu_two_one, C_nu_ones_three]; ring

/-- The two-row rectangular partition $(2, 2) \vdash 4$. -/
def partTwoTwo : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {2, 2} (by decide)

/-- The multiset of parts of `partTwoTwo` is `{2, 2}`. -/
@[simp] theorem partTwoTwo_parts : partTwoTwo.parts = {2, 2} := by
  simp [partTwoTwo, Multiset.filter_eq_self]

/-- The three-part partition $(2, 1, 1) \vdash 4$. -/
def partTwoOneOne : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {2, 1, 1} (by decide)

/-- The multiset of parts of `partTwoOneOne` is `{2, 1, 1}`. -/
@[simp] theorem partTwoOneOne_parts : partTwoOneOne.parts = {2, 1, 1} := by
  simp [partTwoOneOne, Multiset.filter_eq_self]

/-- Exact evaluation of $\rho_5 = -1/120 + \pi^2 / 720 - \zeta(3) / 120 + \pi^4 / 10800$. -/
theorem rho_hook_five :
    rho_hook 5 = -1 / 120 + Real.pi ^ 2 / 720 - (riemannZeta 3).re / 120 + Real.pi ^ 4 / 10800 := by
  rw [rho_hook_def, show Finset.Icc 3 5 = insert 3 {4, 5} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  norm_num [riemannZeta_two_re, riemannZeta_four_re]; ring

/-- Exact evaluation of the hook contribution $C_{(4)}$ at $r = 5$. -/
theorem C_nu_indiscrete_four : C_nu (Nat.Partition.indiscrete 4) =
    -1 / 120 + Real.pi ^ 2 / 720 - (riemannZeta 3).re / 120 + Real.pi ^ 4 / 10800 :=
  (C_nu_indiscrete (r := 5) (by omega)).trans rho_hook_five

/-- Exact evaluation of the depth-$2$ contribution $C_{(3,1)}$ at $r = 5$. -/
theorem C_nu_three_one : C_nu (TauCeti.Nat.Partition.singletonSecondRow 2) =
    1 / 8 - 5 * Real.pi ^ 2 / 288 + (riemannZeta 3).re / 16 - Real.pi ^ 4 / 4320 := by
  have hmult : partMultProd (TauCeti.Nat.Partition.singletonSecondRow 2) = 1 := by
    rw [partMultProd_def, TauCeti.Nat.Partition.singletonSecondRow_parts,
      show ({3, 1} : Multiset ℕ).toFinset = {3, 1} from rfl, Finset.prod_pair (by decide)]; decide
  rw [C_nu_of_sort_two _ (TauCeti.Nat.Partition.sort_parts_singletonSecondRow 2)
    (by omega) le_rfl, hmult, tsum_a_coeff_eq 3, tsum_a_coeff_eq 1, tsum_a_coeff_mul_eq 3 1,
    S_pf_3_1, S_pf_1_1, S_pf_4_2]; norm_num; ring
private lemma sort_parts_partTwoTwo : partTwoTwo.parts.sort (· ≥ ·) = [2, 2] := by
  rw [partTwoTwo_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.sort_singleton]
private lemma sort_parts_partTwoOneOne : partTwoOneOne.parts.sort (· ≥ ·) = [2, 1, 1] := by
  rw [partTwoOneOne_parts, Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp),
    Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

/-- Exact evaluation of the depth-$2$ contribution $C_{(2,2)}$ at $r = 5$. -/
theorem C_nu_two_two :
    C_nu partTwoTwo = 1 / 12 - Real.pi ^ 2 / 72 + (riemannZeta 3).re / 36 + Real.pi ^ 4 / 4320 := by
  have hmult : partMultProd partTwoTwo = 2 := by
    rw [partMultProd_def, partTwoTwo_parts,
      show ({2, 2} : Multiset ℕ).toFinset = {2} by decide, Finset.prod_singleton]; decide
  rw [C_nu_of_sort_two partTwoTwo sort_parts_partTwoTwo (by omega) (by omega), hmult,
    tsum_a_coeff_eq 2, tsum_a_coeff_mul_eq 2 2, S_pf_2_1, S_pf_4_2]; norm_num; ring

/-- Exact evaluation of the depth-$3$ contribution $C_{(2,1,1)}$ at $r = 5$. -/
theorem C_nu_two_one_one : C_nu partTwoOneOne =
    -7 / 8 + Real.pi ^ 2 / 9 - (riemannZeta 3).re / 8 - Real.pi ^ 4 / 1440 := by
  have hmult : partMultProd partTwoOneOne = 2 := by
    rw [partMultProd_def, partTwoOneOne_parts,
      show ({2, 1, 1} : Multiset ℕ).toFinset = {2, 1} by decide, Finset.prod_pair (by decide)]
    decide
  rw [C_nu_of_sort_three_pair partTwoOneOne sort_parts_partTwoOneOne (by omega) le_rfl, hmult,
    tsum_a_coeff_eq 2, tsum_a_coeff_eq 1, tsum_a_coeff_mul_eq 2 1, tsum_a_coeff_pow_eq 1 2,
    tsum_a_coeff_mul_sq_eq 2 1, S_pf_2_1, S_pf_1_1, S_pf_3_2, S_pf_2_2, S_pf_4_3]; norm_num; ring

/-- Exact evaluation of the depth-$4$ contribution $C_{(1,1,1,1)}$ at $r = 5$. -/
theorem C_nu_ones_four :
    C_nu (TauCeti.Nat.Partition.ones 4) = 7 / 8 - 3 * Real.pi ^ 2 / 32 + Real.pi ^ 4 / 1920 := by
  rw [C_nu_eq_of_sort_eq (TauCeti.Nat.Partition.ones 4) (fun _ : Fin 4 ↦ 1) (sort_parts_ones 4),
    partMultProd_ones (by omega)]
  have hprod4 : (fun q : {q : Fin 4 → ℕ // Function.Injective q} ↦
      ∏ i : Fin 4, a_coeff 1 (q.1 i + 1)) =
      fun q ↦ a_coeff 1 (q.1 0 + 1) * a_coeff 1 (q.1 1 + 1) *
        a_coeff 1 (q.1 2 + 1) * a_coeff 1 (q.1 3 + 1) := funext fun _ ↦ Fin.prod_univ_four _
  rw [hprod4, tsum_injective_four_const _ (fun _ ↦ (a_coeff_pos (by omega)).le)
    (summable_a_coeff le_rfl), tsum_a_coeff_eq 1, tsum_a_coeff_pow_eq 1 2, S_pf_1_1, S_pf_2_2,
    tsum_a_coeff_pow_eq 1 3, tsum_a_coeff_pow_eq 1 4, S_pf_3_3, S_pf_4_4]; norm_num; ring

/-- Exact evaluation of $C_5 = 1/5 - \pi^2 / 80 - 31 \zeta(3) / 720 - 7 \pi^4 / 86400$. -/
theorem C_const_five : C_const 5 =
    1 / 5 - Real.pi ^ 2 / 80 - 31 * (riemannZeta 3).re / 720 - 7 * Real.pi ^ 4 / 86400 := by
  rw [C_const_eq_sum_C_nu (by omega), show (5 - 1 : ℕ) = 4 by rfl]
  let L : List (4 : ℕ).Partition := [Nat.Partition.indiscrete 4,
    TauCeti.Nat.Partition.singletonSecondRow 2, partTwoTwo, partTwoOneOne,
    TauCeti.Nat.Partition.ones 4]
  have hmap : L.map (fun p ↦ p.parts.sort (· ≥ ·)) =
      [[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]] := by
    simp only [L, List.map, Nat.Partition.indiscrete_parts (by decide : (4 : ℕ) ≠ 0),
      Multiset.sort_singleton, TauCeti.Nat.Partition.sort_parts_singletonSecondRow,
      sort_parts_partTwoTwo, sort_parts_partTwoOneOne, sort_parts_ones]; rfl
  rw [sum_C_nu_of_sort_list L (by rw [hmap]; decide) fun ν ↦ hmap ▸
    sorted_pos_sum_four (Nat.Partition.sum_sort_parts ν)
      (fun x hx ↦ ν.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx))
      (Multiset.pairwise_sort ν.parts (· ≥ ·))]
  simp only [L, List.map, List.sum_cons, List.sum_nil, add_zero, C_nu_indiscrete_four,
    C_nu_three_one, C_nu_two_two, C_nu_two_one_one, C_nu_ones_four]; ring

end ExactDiagonalEvaluations

end Papers.arxiv_2608_22561
