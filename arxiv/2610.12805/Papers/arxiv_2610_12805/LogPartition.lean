module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Yu Lin, "A Sklar-Type Decomposition for
   Positive Binary Distributions and a Gibbs Interpretation", arXiv:2610.12805 (v1),
   https://arxiv.org/abs/2610.12805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12805.ExponentialFamily
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Bounds.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Log-Partition Function, Spin Covariance Hessian, and Dual Optimization

This module formalizes the exponential-family calculus and duality analysis of Section 4.2 of
`arXiv:2610.12805v1`, establishing the bijection $h \leftrightarrow m$ between one-body
natural parameters $h \in \mathbb{R}^N$ and marginal mean vectors $m \in (-1, 1)^N$ for any
fixed higher-order potential $R(x) = \sum_{|S| \ge 2} J_S \chi_S(x)$.

## Main declarations

* `Papers.«arxiv-2610.12805».fderivLogPartition` and
  `Papers.«arxiv-2610.12805».hasFDerivAt_logPartitionFn`: first derivative
  $\nabla A_R(h) = m(h)$.
* `Papers.«arxiv-2610.12805».covSpin`,
  `Papers.«arxiv-2610.12805».hasFDerivAt_marginalMean_gibbsTable`, and
  `Papers.«arxiv-2610.12805».hasDerivAt_marginalMean_gibbsTable`: Hessian-covariance identity
  $\frac{\partial^2 A_R}{\partial h_i \partial h_j}(h) = \mathrm{Cov}_{p_{R, h}}(X_i, X_j)$.
* `Papers.«arxiv-2610.12805».varLinear`, `Papers.«arxiv-2610.12805».varLinear_pos_of_ne_zero`,
  `Papers.«arxiv-2610.12805».strictConvexOn_logPartitionFn`, and
  `Papers.«arxiv-2610.12805».marginalMean_gibbsTable_injective`: positive definiteness of the
  Hessian, strict convexity of $A_R$, strict monotonicity of $h \mapsto m(h)$, and injectivity.
* `Papers.«arxiv-2610.12805».dualObjective`, `Papers.«arxiv-2610.12805».dualObjective_lower_bound`,
  `Papers.«arxiv-2610.12805».existsUnique_isMinOn_dualObjective`, and
  `Papers.«arxiv-2610.12805».marginalMean_gibbsTable_surjective`: coercivity, compactness,
  unique global minimizer of $\Phi_{R, m}$, and surjectivity of $h \mapsto m(h)$.

## Source correspondence

* Section 4.2 (`subsec:sklar-Npartite`, `eq:logical-loop`, `eq:log-partition`,
  `eq:A-first-derivative`, `eq:mh`, `eq:hessian-covariance`, `eq:hessian-positive`,
  `eq:Phi-def`, `eq:Phi-gradient`, `eq:Phi-coercive`): injectivity and surjectivity of
  $h \mapsto m(h)$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_12805

open scoped BigOperators Topology

/-- Fréchet derivative of the log-partition function $A_R(h)$ at $h$:
$DA_R(h)(v) = \sum_{i=1}^N m_i(p_{R, h}) v_i$. -/
noncomputable def fderivLogPartition {N : ℕ} (R : BinaryConfig N → ℝ) (h : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin N, (marginalMean (gibbsTable R h) i) • ContinuousLinearMap.proj i

theorem fderivLogPartition_def {N : ℕ} (R : BinaryConfig N → ℝ) (h : Fin N → ℝ) :
    fderivLogPartition R h =
      ∑ i : Fin N, (marginalMean (gibbsTable R h) i) • ContinuousLinearMap.proj i := rfl

@[simp]
theorem fderivLogPartition_apply {N : ℕ} (R : BinaryConfig N → ℝ) (h v : Fin N → ℝ) :
    fderivLogPartition R h v = ∑ i : Fin N, marginalMean (gibbsTable R h) i * v i := by
  simp [fderivLogPartition]

/-- First-derivative identity $\nabla A_R(h) = m(h)$ (`eq:A-first-derivative`, `eq:mh`). -/
theorem hasFDerivAt_logPartitionFn {N : ℕ} (R : BinaryConfig N → ℝ) (h : Fin N → ℝ) :
    HasFDerivAt (logPartitionFn R) (fderivLogPartition R h) h := by
  have hexp_term : ∀ x : BinaryConfig N,
      HasFDerivAt (fun h' : Fin N → ℝ => Real.exp (R x + ∑ i : Fin N, h' i * spinVal (x i)))
        (Real.exp (R x + ∑ i : Fin N, h i * spinVal (x i)) •
          (∑ i : Fin N, (spinVal (x i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i)) h := by
    intro x
    have hlin : HasFDerivAt (fun h' : Fin N → ℝ => R x + ∑ i : Fin N, h' i * spinVal (x i))
        (∑ i : Fin N, (spinVal (x i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i) h := by
      refine (HasFDerivAt.fun_sum (𝕜 := ℝ) fun i _ => ?_).const_add (R x)
      convert ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ)
        i).hasFDerivAt.const_smul (spinVal (x i))) using 1
      ext h'
      simp [mul_comm]
    exact (Real.hasDerivAt_exp _).comp_hasFDerivAt h hlin
  have hZ : HasFDerivAt (partitionFn R)
      (∑ x : BinaryConfig N, Real.exp (R x + ∑ i : Fin N, h i * spinVal (x i)) •
        (∑ i : Fin N, (spinVal (x i)) • ContinuousLinearMap.proj i)) h :=
    HasFDerivAt.fun_sum (𝕜 := ℝ) fun x _ => hexp_term x
  have hlog := (Real.hasDerivAt_log (partitionFn_pos R h).ne').comp_hasFDerivAt h hZ
  have heq_fn : logPartitionFn R = Real.log ∘ partitionFn R := by
    ext h'
    exact logPartitionFn_def R h'
  rw [heq_fn]
  convert hlog using 1
  ext v
  simp only [fderivLogPartition_apply, smul_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, marginalMean_def, prob_gibbsTable]
  have hlhs : ∑ i : Fin N,
      (∑ x : BinaryConfig N, spinVal (x i) *
        (Real.exp (R x + ∑ k : Fin N, h k * spinVal (x k)) / partitionFn R h)) * v i =
      ∑ x : BinaryConfig N, ∑ i : Fin N,
        spinVal (x i) *
          (Real.exp (R x + ∑ k : Fin N, h k * spinVal (x k)) / partitionFn R h) * v i := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  have hrhs : ∑ x : BinaryConfig N, (partitionFn R h)⁻¹ *
      (Real.exp (R x + ∑ k : Fin N, h k * spinVal (x k)) *
        ∑ i : Fin N, spinVal (x i) * v i) =
      ∑ x : BinaryConfig N, ∑ i : Fin N,
        (partitionFn R h)⁻¹ *
          (Real.exp (R x + ∑ k : Fin N, h k * spinVal (x k)) * (spinVal (x i) * v i)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  rw [hlhs, Finset.mul_sum, hrhs]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  have hZ_ne : partitionFn R h ≠ 0 := (partitionFn_pos R h).ne'
  field_simp [hZ_ne]

/-- Covariance $\mathrm{Cov}_p(X_i, X_j) = \mathbb{E}_p[(X_i - \mathbb{E}_p X_i)
(X_j - \mathbb{E}_p X_j)]$. -/
noncomputable def covSpin {N : ℕ} (p : PMF (BinaryConfig N)) (i j : Fin N) : ℝ :=
  ∑ x : BinaryConfig N,
    (spinVal (x i) - marginalMean p i) * (spinVal (x j) - marginalMean p j) * prob p x

theorem covSpin_def {N : ℕ} (p : PMF (BinaryConfig N)) (i j : Fin N) :
    covSpin p i j = ∑ x : BinaryConfig N,
      (spinVal (x i) - marginalMean p i) * (spinVal (x j) - marginalMean p j) * prob p x := rfl

theorem covSpin_eq_sum_mul_sub {N : ℕ} (p : PMF (BinaryConfig N)) (i j : Fin N) :
    covSpin p i j =
      (∑ x : BinaryConfig N, spinVal (x i) * spinVal (x j) * prob p x) -
        marginalMean p i * marginalMean p j := by
  rw [covSpin_def]
  have hterm : ∀ x : BinaryConfig N,
      (spinVal (x i) - marginalMean p i) * (spinVal (x j) - marginalMean p j) * prob p x =
        spinVal (x i) * spinVal (x j) * prob p x -
          marginalMean p i * (spinVal (x j) * prob p x) -
          marginalMean p j * (spinVal (x i) * prob p x) +
          (marginalMean p i * marginalMean p j) * prob p x := fun x => by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← marginalMean_def, sum_prob, mul_one]
  ring

theorem covSpin_symm {N : ℕ} (p : PMF (BinaryConfig N)) (i j : Fin N) :
    covSpin p i j = covSpin p j i := by
  simp only [covSpin_def]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Hessian-covariance identity (`eq:hessian-covariance`): the Fréchet derivative of
$h \mapsto m_i(p_{R, h}) = \frac{\partial A_R}{\partial h_i}(h)$ at $h$ is
$v \mapsto \sum_{j=1}^N \mathrm{Cov}_{p_{R, h}}(X_i, X_j)\, v_j$. -/
theorem hasFDerivAt_marginalMean_gibbsTable {N : ℕ} (R : BinaryConfig N → ℝ)
    (h : Fin N → ℝ) (i : Fin N) :
    HasFDerivAt (fun h' : Fin N → ℝ => marginalMean (gibbsTable R h') i)
      (∑ j : Fin N, covSpin (gibbsTable R h) i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j) h := by
  let w : BinaryConfig N → (Fin N → ℝ) → ℝ := fun x h' =>
    Real.exp (R x + ∑ k : Fin N, h' k * spinVal (x k))
  let Lx : BinaryConfig N → ((Fin N → ℝ) →L[ℝ] ℝ) := fun x =>
    ∑ k : Fin N,
      (spinVal (x k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) k
  have hw_deriv : ∀ x : BinaryConfig N, HasFDerivAt (w x) (w x h • Lx x) h := by
    intro x
    have hlin : HasFDerivAt (fun h' : Fin N → ℝ => R x + ∑ k : Fin N, h' k * spinVal (x k))
        (Lx x) h := by
      refine (HasFDerivAt.fun_sum (𝕜 := ℝ) fun k _ => ?_).const_add (R x)
      convert ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ)
        k).hasFDerivAt.const_smul (spinVal (x k))) using 1
      ext h'; simp [mul_comm]
    exact (Real.hasDerivAt_exp _).comp_hasFDerivAt h hlin
  let Z : (Fin N → ℝ) → ℝ := fun h' => ∑ x : BinaryConfig N, w x h'
  let Ni : (Fin N → ℝ) → ℝ := fun h' => ∑ x : BinaryConfig N, spinVal (x i) * w x h'
  have hZ : HasFDerivAt Z (∑ x : BinaryConfig N, w x h • Lx x) h :=
    HasFDerivAt.fun_sum (𝕜 := ℝ) fun x _ => hw_deriv x
  have hNi : HasFDerivAt Ni (∑ x : BinaryConfig N, spinVal (x i) • (w x h • Lx x)) h :=
    HasFDerivAt.fun_sum (𝕜 := ℝ) fun x _ => (hw_deriv x).const_smul (spinVal (x i))
  have hZ_ne : Z h ≠ 0 := (partitionFn_pos R h).ne'
  have hZ_inv : HasFDerivAt (fun h' => (Z h')⁻¹)
      ((-(Z h ^ 2)⁻¹) • (∑ x : BinaryConfig N, w x h • Lx x)) h :=
    (hasDerivAt_inv hZ_ne).comp_hasFDerivAt h hZ
  have hmul := hNi.mul hZ_inv
  have heq : (fun h' => marginalMean (gibbsTable R h') i) = fun h' => Ni h' * (Z h')⁻¹ := by
    ext h'
    simp only [marginalMean_def, prob_gibbsTable, partitionFn_def, Ni, Z, w, div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  convert hmul using 1
  ext v
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Lx]
  have hp_eq : ∀ x : BinaryConfig N, prob (gibbsTable R h) x = w x h / Z h := fun x => by
    simp only [prob_gibbsTable, partitionFn_def, w, Z]
  have hcov : ∑ j : Fin N, covSpin (gibbsTable R h) i j * v j =
      (∑ x : BinaryConfig N, spinVal (x i) * (∑ j : Fin N, spinVal (x j) * v j) *
          (w x h / Z h)) -
        (∑ x : BinaryConfig N, spinVal (x i) * (w x h / Z h)) *
          (∑ x : BinaryConfig N, (∑ j : Fin N, spinVal (x j) * v j) * (w x h / Z h)) := by
    simp_rw [covSpin_eq_sum_mul_sub, sub_mul, Finset.sum_sub_distrib, ← hp_eq]
    congr 1
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    · have hm : marginalMean (gibbsTable R h) i =
          ∑ x : BinaryConfig N, spinVal (x i) * prob (gibbsTable R h) x := marginalMean_def _ _
      rw [← hm]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [marginalMean_def, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
  rw [hcov]
  have hNi_eq : Ni h = Z h * ∑ x : BinaryConfig N, spinVal (x i) * (w x h / Z h) := by
    dsimp [Ni]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by field_simp [hZ_ne]
  have hSum1 :
      ∑ x : BinaryConfig N, spinVal (x i) * (w x h * ∑ k : Fin N, spinVal (x k) * v k) =
        Z h * ∑ x : BinaryConfig N, spinVal (x i) * (∑ j : Fin N, spinVal (x j) * v j) *
          (w x h / Z h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by field_simp [hZ_ne]
  have hSum2 : ∑ x : BinaryConfig N, w x h * ∑ k : Fin N, spinVal (x k) * v k =
      Z h * ∑ x : BinaryConfig N, (∑ j : Fin N, spinVal (x j) * v j) * (w x h / Z h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by field_simp [hZ_ne]
  rw [hNi_eq, hSum1, hSum2]
  field_simp [hZ_ne]
  ring

/-- Partial-derivative form of the Hessian-covariance identity (`eq:hessian-covariance`):
$\frac{\partial}{\partial h_j} m_i(h) = \mathrm{Cov}_{p_{R, h}}(X_i, X_j)$. -/
theorem hasDerivAt_marginalMean_gibbsTable {N : ℕ} (R : BinaryConfig N → ℝ)
    (h : Fin N → ℝ) (i j : Fin N) :
    HasDerivAt (fun s : ℝ => marginalMean (gibbsTable R (h + s • Pi.single j (1 : ℝ))) i)
      (covSpin (gibbsTable R h) i j) 0 := by
  have hline : HasDerivAt (fun s : ℝ => h + s • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add h
  have hf := hasFDerivAt_marginalMean_gibbsTable R h i
  have hcomp := hf.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  simpa [Function.comp_def, Pi.single_apply] using hcomp

/-- Variance
$\mathrm{Var}_p(v \cdot X) = \mathbb{E}_p[(v \cdot X - \mathbb{E}_p(v \cdot X))^2]$
of a linear combination of spins. -/
noncomputable def varLinear {N : ℕ} (p : PMF (BinaryConfig N)) (v : Fin N → ℝ) : ℝ :=
  ∑ x : BinaryConfig N,
    (∑ i : Fin N, v i * (spinVal (x i) - marginalMean p i)) ^ 2 * prob p x

theorem varLinear_def {N : ℕ} (p : PMF (BinaryConfig N)) (v : Fin N → ℝ) :
    varLinear p v = ∑ x : BinaryConfig N,
      (∑ i : Fin N, v i * (spinVal (x i) - marginalMean p i)) ^ 2 * prob p x := rfl

/-- Quadratic form identity $v^T H v = \mathrm{Var}_p(v \cdot X)$ (`eq:hessian-positive`). -/
theorem quadratic_covSpin_eq_varLinear {N : ℕ} (p : PMF (BinaryConfig N)) (v : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, v i * v j * covSpin p i j = varLinear p v := by
  dsimp [covSpin, varLinear]
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsq : (∑ i : Fin N, v i * (spinVal (x i) - marginalMean p i)) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N,
        v i * v j * ((spinVal (x i) - marginalMean p i) *
          (spinVal (x j) - marginalMean p j)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Strict positivity $\mathrm{Var}_p(v \cdot X) > 0$ for every nonzero direction
$v \neq 0$ under a strictly positive binary distribution $p$. -/
theorem varLinear_pos_of_ne_zero {N : ℕ} {p : PMF (BinaryConfig N)} (hp : IsPositiveTable p)
    {v : Fin N → ℝ} (hv : v ≠ 0) :
    0 < varLinear p v := by
  classical
  have hnonneg : ∀ x ∈ (Finset.univ : Finset (BinaryConfig N)),
      0 ≤ (∑ i : Fin N, v i * (spinVal (x i) - marginalMean p i)) ^ 2 * prob p x := fun x _ =>
    mul_nonneg (sq_nonneg _) (prob_nonneg p x)
  have hsum_nonneg : 0 ≤ varLinear p v := Finset.sum_nonneg hnonneg
  refine lt_of_le_of_ne hsum_nonneg (Ne.symm ?_)
  intro hzero
  have hall_zero : ∀ x : BinaryConfig N,
      (∑ i : Fin N, v i * (spinVal (x i) - marginalMean p i)) ^ 2 * prob p x = 0 := by
    intro x
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hzero x (Finset.mem_univ x)
  have hconst : ∀ x : BinaryConfig N,
      ∑ i : Fin N, v i * spinVal (x i) = ∑ i : Fin N, v i * marginalMean p i := by
    intro x
    have hmul0 := hall_zero x
    have hsq0 : (∑ i : Fin N, v i * (spinVal (x i) - marginalMean p i)) ^ 2 = 0 :=
      (mul_eq_zero.1 hmul0).resolve_right (hp.prob_pos x).ne'
    have hlin0 : ∑ i : Fin N, v i * (spinVal (x i) - marginalMean p i) = 0 :=
      sq_eq_zero_iff.1 hsq0
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hlin0
    exact sub_eq_zero.1 hlin0
  have hex : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let xPlus : BinaryConfig N := fun _ => 1
  let xFlip : BinaryConfig N := Function.update xPlus i₀ (-1)
  have heq1 := hconst xPlus
  have heq2 := hconst xFlip
  have hdiff : ∑ i : Fin N, v i * spinVal (xPlus i) - ∑ i : Fin N, v i * spinVal (xFlip i) =
      2 * v i₀ := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_single i₀
        (fun i _ hne => by simp [xPlus, xFlip, hne])
        (fun hmem => absurd (Finset.mem_univ i₀) hmem)]
    simp [xPlus, xFlip]
    ring
  have hzero2 : 2 * v i₀ = 0 := by linarith
  exact hi₀ (by linarith)

/-- Second directional derivative of $A_R$ along $t \mapsto h + t v$ equals
$\mathrm{Var}_{p_{R, h + t v}}(v \cdot X)$. -/
theorem hasDerivAt_lineLogPartition_deriv {N : ℕ} (R : BinaryConfig N → ℝ) (h v : Fin N → ℝ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ i : Fin N, v i * marginalMean (gibbsTable R (h + s • v)) i)
      (varLinear (gibbsTable R (h + t • v)) v) t := by
  let w : BinaryConfig N → ℝ → ℝ := fun x s =>
    Real.exp (R x + ∑ i : Fin N, (h i + s * v i) * spinVal (x i))
  let a : BinaryConfig N → ℝ := fun x => ∑ i : Fin N, v i * spinVal (x i)
  have hw_deriv : ∀ x s, HasDerivAt (w x) (a x * w x s) s := by
    intro x s
    have hinner : HasDerivAt (fun r : ℝ => R x + ∑ i : Fin N, (h i + r * v i) * spinVal (x i))
        (a x) s := by
      have hsum : HasDerivAt (fun r : ℝ => ∑ i : Fin N, (h i + r * v i) * spinVal (x i))
          (∑ i : Fin N, (1 * v i) * spinVal (x i)) s := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        exact (((hasDerivAt_id s).mul_const (v i)).const_add (h i)).mul_const (spinVal (x i))
      simpa [a, mul_assoc] using hsum.const_add (R x)
    simpa [w, mul_comm] using hinner.exp
  let Z : ℝ → ℝ := fun s => ∑ x : BinaryConfig N, w x s
  let M : ℝ → ℝ := fun s => ∑ x : BinaryConfig N, a x * w x s
  have hZ_deriv : HasDerivAt Z (M t) t :=
    HasDerivAt.fun_sum fun x _ => hw_deriv x t
  have hM_deriv : HasDerivAt M (∑ x : BinaryConfig N, a x ^ 2 * w x t) t := by
    have hterm : ∀ x : BinaryConfig N,
        HasDerivAt (fun s => a x * w x s) (a x ^ 2 * w x t) t := fun x => by
      simpa [sq, mul_assoc] using (hw_deriv x t).const_mul (a x)
    exact HasDerivAt.fun_sum fun x _ => hterm x
  have hZ_eq : ∀ s, Z s = partitionFn R (h + s • v) := fun _ => rfl
  have hZ_ne : Z t ≠ 0 := (partitionFn_pos R (h + t • v)).ne'
  have hdiv : HasDerivAt (fun s => M s / Z s)
      (((∑ x : BinaryConfig N, a x ^ 2 * w x t) * Z t - M t * M t) / Z t ^ 2) t :=
    hM_deriv.div hZ_deriv hZ_ne
  have heq_fun : (fun s : ℝ => ∑ i : Fin N, v i * marginalMean (gibbsTable R (h + s • v)) i) =
      fun s => M s / Z s := by
    ext s
    simp only [marginalMean_def, prob_gibbsTable, M, Z, a, w, hZ_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq_fun]
  convert hdiv using 1
  have hμ : M t / Z t = ∑ i : Fin N, v i * marginalMean (gibbsTable R (h + t • v)) i := by
    simpa using (congrFun heq_fun t).symm
  have hvar_expand : varLinear (gibbsTable R (h + t • v)) v =
      (∑ x : BinaryConfig N, a x ^ 2 * prob (gibbsTable R (h + t • v)) x) -
        (∑ i : Fin N, v i * marginalMean (gibbsTable R (h + t • v)) i) ^ 2 := by
    have hdiff_id : ∀ x : BinaryConfig N,
        ∑ i : Fin N, v i * (spinVal (x i) - marginalMean (gibbsTable R (h + t • v)) i) =
          a x - ∑ i : Fin N, v i * marginalMean (gibbsTable R (h + t • v)) i := by
      intro x
      dsimp [a]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hmean_a : ∑ x : BinaryConfig N, a x * prob (gibbsTable R (h + t • v)) x =
        ∑ i : Fin N, v i * marginalMean (gibbsTable R (h + t • v)) i := by
      dsimp [a]
      simp_rw [marginalMean_def, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
    have hmid : ∑ x : BinaryConfig N,
        2 * a x * (∑ i : Fin N, v i * marginalMean (gibbsTable R (h + t • v)) i) *
          prob (gibbsTable R (h + t • v)) x =
        2 * (∑ i : Fin N, v i * marginalMean (gibbsTable R (h + t • v)) i) ^ 2 := by
      calc
        _ = 2 * (∑ i : Fin N, v i * marginalMean (gibbsTable R (h + t • v)) i) *
              ∑ x : BinaryConfig N, a x * prob (gibbsTable R (h + t • v)) x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        _ = 2 * (∑ i : Fin N, v i * marginalMean (gibbsTable R (h + t • v)) i) ^ 2 := by
          rw [hmean_a]; ring
    dsimp [varLinear]
    simp_rw [hdiff_id, sub_sq, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, sum_prob, mul_one]
    linarith [hmid]
  rw [hvar_expand, ← hμ]
  have hp_eq : ∀ x : BinaryConfig N,
      prob (gibbsTable R (h + t • v)) x = w x t / Z t := fun x => by
    simp only [prob_gibbsTable, partitionFn_def, w, Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hp_eq, ← mul_div_assoc]
  rw [← Finset.sum_div]
  field_simp [hZ_ne]

/-- Strict convexity of the log-partition function $A_R(h)$ (`eq:hessian-positive`). -/
theorem strictConvexOn_logPartitionFn {N : ℕ} (R : BinaryConfig N → ℝ) :
    StrictConvexOn ℝ Set.univ (logPartitionFn R) := by
  refine ⟨convex_univ, fun h₁ _ h₂ _ hne a b ha hb hab => ?_⟩
  let v : Fin N → ℝ := h₂ - h₁
  have hv : v ≠ 0 := sub_ne_zero.2 hne.symm
  let φ : ℝ → ℝ := fun t => logPartitionFn R (h₁ + t • v)
  let φ' : ℝ → ℝ := fun t => ∑ i : Fin N, v i * marginalMean (gibbsTable R (h₁ + t • v)) i
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => h₁ + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add h₁
    have hcomp := (hasFDerivAt_logPartitionFn R (h₁ + t • v)).comp_hasDerivAt t hline
    simpa [φ, φ', mul_comm, Function.comp_def] using hcomp
  have hφ'_mono : StrictMono φ' := by
    refine strictMono_of_deriv_pos fun t => ?_
    rw [(hasDerivAt_lineLogPartition_deriv R h₁ v t).deriv]
    exact varLinear_pos_of_ne_zero (isPositiveTable_gibbsTable R _) hv
  have hcont0b : ContinuousOn φ (Set.Icc 0 b) :=
    fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt
  have hcontb1 : ContinuousOn φ (Set.Icc b 1) :=
    fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt
  have hb1 : b < 1 := by linarith
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hb hcont0b
    (fun t _ => hφ_deriv t)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hb1 hcontb1
    (fun t _ => hφ_deriv t)
  have hc_lt : φ' c₁ < φ' c₂ := hφ'_mono (lt_trans hc₁_mem.2 hc₂_mem.1)
  have hslope : (φ b - φ 0) / (b - 0) < (φ 1 - φ b) / (1 - b) := by
    simpa [hc₁_eq, hc₂_eq] using hc_lt
  have h1b : 1 - b = a := by linarith
  rw [sub_zero, h1b] at hslope
  have hmul : (φ b - φ 0) * a < (φ 1 - φ b) * b := by
    have := (div_lt_div_iff₀ hb ha).1 hslope
    linarith
  have hcomb : a • h₁ + b • h₂ = h₁ + b • v := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, v]
    have ha' : a = 1 - b := by linarith
    rw [ha']
    ring
  have hφ0 : φ 0 = logPartitionFn R h₁ := by simp [φ]
  have hφ1 : φ 1 = logPartitionFn R h₂ := by
    have hv1 : h₁ + (1 : ℝ) • v = h₂ := by ext i; simp [v]
    dsimp [φ]
    rw [hv1]
  have hφb : φ b = logPartitionFn R (a • h₁ + b • h₂) := by rw [hcomb]
  have hstrict : φ b < a * φ 0 + b * φ 1 := by
    have hlin1 : φ b = φ b * a + φ b * b := by rw [← mul_add, hab, mul_one]
    have hmul' : φ b * a - a * φ 0 < b * φ 1 - φ b * b := by linear_combination hmul
    linarith
  simp only [smul_eq_mul]
  rw [hφ0, hφ1, hφb] at hstrict
  exact hstrict

/-- Step 1 (Strict monotonicity and injectivity of $h \mapsto m(h)$): if $h_1 \neq h_2$, then
$\langle m(h_2) - m(h_1), h_2 - h_1 \rangle > 0$, and in particular $m(h_1) \neq m(h_2)$. -/
theorem marginalMean_gibbsTable_strictMono {N : ℕ} (R : BinaryConfig N → ℝ)
    {h₁ h₂ : Fin N → ℝ} (hne : h₁ ≠ h₂) :
    0 < ∑ i : Fin N, (h₂ i - h₁ i) *
      (marginalMean (gibbsTable R h₂) i - marginalMean (gibbsTable R h₁) i) := by
  let v : Fin N → ℝ := h₂ - h₁
  have hv : v ≠ 0 := sub_ne_zero.2 hne.symm
  let g : ℝ → ℝ := fun t => ∑ i : Fin N, v i * marginalMean (gibbsTable R (h₁ + t • v)) i
  have hlt : g 0 < g 1 := by
    refine strictMono_of_deriv_pos (fun t => ?_) zero_lt_one
    rw [(hasDerivAt_lineLogPartition_deriv R h₁ v t).deriv]
    exact varLinear_pos_of_ne_zero (isPositiveTable_gibbsTable R _) hv
  have hg0 : g 0 = ∑ i : Fin N, v i * marginalMean (gibbsTable R h₁) i := by simp [g]
  have hg1 : g 1 = ∑ i : Fin N, v i * marginalMean (gibbsTable R h₂) i := by
    have hh : h₁ + (1 : ℝ) • v = h₂ := by ext i; simp [v]
    dsimp [g]
    rw [hh]
  rw [hg0, hg1] at hlt
  have hdiff : ∑ i : Fin N, v i * marginalMean (gibbsTable R h₂) i -
      ∑ i : Fin N, v i * marginalMean (gibbsTable R h₁) i =
      ∑ i : Fin N, (h₂ i - h₁ i) *
        (marginalMean (gibbsTable R h₂) i - marginalMean (gibbsTable R h₁) i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by dsimp [v]; ring
  linarith

/-- Injectivity of the marginal-mean map $h \mapsto m(p_{R, h})$. -/
theorem marginalMean_gibbsTable_injective {N : ℕ} (R : BinaryConfig N → ℝ) :
    Function.Injective (fun h : Fin N → ℝ => marginalMean (gibbsTable R h)) := by
  intro h₁ h₂ heq
  by_contra hne
  have hpos := marginalMean_gibbsTable_strictMono R hne
  have h12 : marginalMean (gibbsTable R h₁) = marginalMean (gibbsTable R h₂) := heq
  rw [h12] at hpos
  simp at hpos

/-- Dual convex objective $\Phi_{R, m}(h) = A_R(h) - \langle m, h \rangle$ (`eq:Phi-def`). -/
noncomputable def dualObjective {N : ℕ} (R : BinaryConfig N → ℝ) (m h : Fin N → ℝ) : ℝ :=
  logPartitionFn R h - ∑ i : Fin N, m i * h i

theorem dualObjective_def {N : ℕ} (R : BinaryConfig N → ℝ) (m h : Fin N → ℝ) :
    dualObjective R m h = logPartitionFn R h - ∑ i : Fin N, m i * h i := rfl

theorem continuous_dualObjective {N : ℕ} (R : BinaryConfig N → ℝ) (m : Fin N → ℝ) :
    Continuous (dualObjective R m) := by
  have heq : dualObjective R m = fun h =>
      Real.log (∑ x : BinaryConfig N, Real.exp (R x + ∑ i : Fin N, h i * spinVal (x i))) -
        ∑ i : Fin N, m i * h i := by
    ext h
    rw [dualObjective_def, logPartitionFn_def, partitionFn_def]
  rw [heq]
  fun_prop (disch := intro h; exact (partitionFn_pos R h).ne')

theorem strictConvexOn_dualObjective {N : ℕ} (R : BinaryConfig N → ℝ) (m : Fin N → ℝ) :
    StrictConvexOn ℝ Set.univ (dualObjective R m) := by
  refine ⟨convex_univ, fun h₁ _ h₂ _ hne a b ha hb hab => ?_⟩
  have hA := (strictConvexOn_logPartitionFn R).2
    (Set.mem_univ h₁) (Set.mem_univ h₂) hne ha hb hab
  have hlin : ∑ i : Fin N, m i * ((a • h₁ + b • h₂) i) =
      a * (∑ i : Fin N, m i * h₁ i) + b * (∑ i : Fin N, m i * h₂ i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp only [dualObjective_def, smul_eq_mul] at hA ⊢
  linarith [hA, hlin]

/-- Coercivity lower bound (`eq:Phi-lower-bound`, `eq:Phi-coercive`): for $m \in (-1, 1)^N$ and all
$h \in \mathbb{R}^N$,
$R_{\min} + (1 - \|m\|_\infty) \|h\|_\infty \le \Phi_{R, m}(h)$. -/
theorem dualObjective_lower_bound {N : ℕ} (R : BinaryConfig N → ℝ) {m : Fin N → ℝ}
    (hm : ∀ i : Fin N, m i ∈ Set.Ioo (-1 : ℝ) 1) (h : Fin N → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty R + (1 - ‖m‖) * ‖h‖ ≤ dualObjective R m h := by
  let Rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty R
  let xStar : BinaryConfig N := fun i => if 0 ≤ h i then 1 else -1
  have hinner : ∑ i : Fin N, h i * spinVal (xStar i) = ∑ i : Fin N, |h i| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [xStar]
    split_ifs with hhi
    · simp [abs_of_nonneg hhi]
    · push Not at hhi
      simp [abs_of_neg hhi]
  have hRmin : Rmin ≤ R xStar := Finset.inf'_le R (Finset.mem_univ xStar)
  have hexp_le : Real.exp (R xStar + ∑ i : Fin N, |h i|) ≤ partitionFn R h := by
    rw [← hinner, partitionFn_def]
    exact Finset.single_le_sum
      (f := fun x : BinaryConfig N => Real.exp (R x + ∑ i : Fin N, h i * spinVal (x i)))
      (fun x _ => (Real.exp_pos _).le) (Finset.mem_univ xStar)
  have hA_ge : Rmin + ∑ i : Fin N, |h i| ≤ logPartitionFn R h := by
    calc
      Rmin + ∑ i : Fin N, |h i| ≤ R xStar + ∑ i : Fin N, |h i| := by linarith
      _ = Real.log (Real.exp (R xStar + ∑ i : Fin N, |h i|)) := (Real.log_exp _).symm
      _ ≤ logPartitionFn R h := Real.log_le_log (Real.exp_pos _) hexp_le
  have hm_norm : ‖m‖ < 1 := by
    rw [pi_norm_lt_iff zero_lt_one]
    intro i
    rw [Real.norm_eq_abs, abs_lt]
    exact hm i
  have hmh_le : ∑ i : Fin N, m i * h i ≤ ‖m‖ * ∑ i : Fin N, |h i| := by
    calc
      ∑ i : Fin N, m i * h i ≤ ∑ i : Fin N, |m i * h i| :=
        Finset.sum_le_sum fun i _ => le_abs_self _
      _ = ∑ i : Fin N, |m i| * |h i| := by simp_rw [abs_mul]
      _ ≤ ∑ i : Fin N, ‖m‖ * |h i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hmi : |m i| ≤ ‖m‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm m i
        exact mul_le_mul_of_nonneg_right hmi (abs_nonneg _)
      _ = ‖m‖ * ∑ i : Fin N, |h i| := by rw [← Finset.mul_sum]
  have hh_norm_le : ‖h‖ ≤ ∑ i : Fin N, |h i| := by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg (h j))]
    intro i
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i)
  have h1m : 0 ≤ 1 - ‖m‖ := by linarith
  rw [dualObjective_def]
  calc
    Rmin + (1 - ‖m‖) * ‖h‖ ≤ Rmin + (1 - ‖m‖) * ∑ i : Fin N, |h i| := by
      gcongr
    _ = (Rmin + ∑ i : Fin N, |h i|) - ‖m‖ * ∑ i : Fin N, |h i| := by ring
    _ ≤ logPartitionFn R h - ∑ i : Fin N, m i * h i := by linarith

/-- Existence and uniqueness of the global minimizer of $\Phi_{R, m}$ for $m \in (-1, 1)^N$. -/
theorem existsUnique_isMinOn_dualObjective {N : ℕ} (R : BinaryConfig N → ℝ) {m : Fin N → ℝ}
    (hm : ∀ i : Fin N, m i ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃! hStar : Fin N → ℝ, IsMinOn (dualObjective R m) Set.univ hStar := by
  let K : Set (Fin N → ℝ) := {h | dualObjective R m h ≤ dualObjective R m 0}
  let Rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty R
  have hm_norm : ‖m‖ < 1 := by
    rw [pi_norm_lt_iff zero_lt_one]
    intro i
    rw [Real.norm_eq_abs, abs_lt]
    exact hm i
  have h1m : 0 < 1 - ‖m‖ := sub_pos.2 hm_norm
  have hK_closed : IsClosed K := isClosed_le (continuous_dualObjective R m) continuous_const
  have hK_bounded : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin N → ℝ)]
    refine ⟨max 0 ((dualObjective R m 0 - Rmin) / (1 - ‖m‖)), fun h hh => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlow := dualObjective_lower_bound R hm h
    have hle : (1 - ‖m‖) * ‖h‖ ≤ dualObjective R m 0 - Rmin := by
      change dualObjective R m h ≤ dualObjective R m 0 at hh
      linarith
    have hdiv : ‖h‖ ≤ (dualObjective R m 0 - Rmin) / (1 - ‖m‖) :=
      (le_div_iff₀' h1m).2 hle
    exact le_trans hdiv (le_max_right _ _)
  have hK_compact : IsCompact K := Metric.isCompact_iff_isClosed_bounded.2 ⟨hK_closed, hK_bounded⟩
  have h0_mem : (0 : Fin N → ℝ) ∈ K := show dualObjective R m 0 ≤ dualObjective R m 0 from le_rfl
  obtain ⟨hStar, hhStar_mem, hhStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨0, h0_mem⟩ (continuous_dualObjective R m).continuousOn
  have hglobal : IsMinOn (dualObjective R m) Set.univ hStar := by
    intro h _
    by_cases hhK : h ∈ K
    · exact hhStar_min hhK
    · have hgt : dualObjective R m 0 < dualObjective R m h := lt_of_not_ge hhK
      have hle0 : dualObjective R m hStar ≤ dualObjective R m 0 := hhStar_mem
      exact le_trans hle0 hgt.le
  refine ⟨hStar, hglobal, fun h' hh' => ?_⟩
  by_contra hne
  have hmid := (strictConvexOn_dualObjective R m).2 (Set.mem_univ hStar) (Set.mem_univ h')
    (Ne.symm hne) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle1 : dualObjective R m hStar ≤
      dualObjective R m ((1 / 2 : ℝ) • hStar + (1 / 2 : ℝ) • h') :=
    hglobal (Set.mem_univ _)
  have hle2 : dualObjective R m h' ≤ dualObjective R m hStar := hh' (Set.mem_univ _)
  have hle3 : dualObjective R m hStar ≤ dualObjective R m h' := hglobal (Set.mem_univ _)
  simp only [smul_eq_mul] at hmid
  linarith

/-- Step 2 (Surjectivity of $h \mapsto m(h)$): every target marginal mean vector
$m \in (-1, 1)^N$ is realized by a unique natural parameter vector $h^* \in \mathbb{R}^N$. -/
theorem marginalMean_gibbsTable_surjective {N : ℕ} (R : BinaryConfig N → ℝ) {m : Fin N → ℝ}
    (hm : ∀ i : Fin N, m i ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ hStar : Fin N → ℝ, marginalMean (gibbsTable R hStar) = m := by
  obtain ⟨hStar, hglobal, _⟩ := existsUnique_isMinOn_dualObjective R hm
  have hlocal : IsLocalMin (dualObjective R m) hStar :=
    Filter.Eventually.of_forall fun h => hglobal (Set.mem_univ h)
  have hfderiv_obj : HasFDerivAt (dualObjective R m)
      (fderivLogPartition R hStar - ∑ i : Fin N, (m i) • ContinuousLinearMap.proj i) hStar := by
    refine (hasFDerivAt_logPartitionFn R hStar).sub (HasFDerivAt.fun_sum (𝕜 := ℝ) fun i _ => ?_)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ)
      i).hasFDerivAt.const_smul (m i)
  have hfermat := hlocal.hasFDerivAt_eq_zero hfderiv_obj
  refine ⟨hStar, funext fun i => ?_⟩
  have heval := DFunLike.congr_fun hfermat (Pi.single i (1 : ℝ))
  simp only [sub_apply, fderivLogPartition_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_apply, sub_eq_zero] at heval
  exact heval

end Papers.arxiv_2610_12805
